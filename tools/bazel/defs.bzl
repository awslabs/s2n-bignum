"""Rules that check s2n-bignum's HOL Light proofs with Bazel.

A `hol_library` is one HOL Light source file. It lists the files its
`needs`/`loadt` lines load (`deps`) and the objects it reads (`objects`),
and carries both transitively, as OCaml libraries do. `s2n_proof` checks
one Make proof target on top of its architecture's base.

Each action runs in a private directory tree that holds only its declared
inputs, at their repository paths (tools/bazel/actions.py). A proof that
reads a repository file its target does not declare fails; it can't
silently miss a dependency.

The steps are those of `make fork-proofs` (tools/proof_batch): objects come
from the architecture Makefile, the base and plugins from compiler.py, and
proofs fork from a base that is initialized once per worker process.
"""

HolLibInfo = provider(
    doc = "The HOL Light sources and objects that loading a file needs.",
    fields = {
        "files": "depset of sources that inline_load.ml reads",
        "objects": "depset of objects that the code reads when it runs",
        "src": "the library's own source file",
    },
)

_TOOLS = {
    "_actions": attr.label(default = "//tools/bazel:actions.py", allow_single_file = True),
    "_worker": attr.label(default = "//tools/bazel:proof_worker.py", allow_single_file = True),
    "_tree": attr.label(default = "//tools/bazel:tree.py", allow_single_file = True),
    "_serve": attr.label(default = "//tools/bazel:serve.ml", allow_single_file = True),
    "_batch": attr.label(default = "//:proof_batch"),
    "_proof_tools": attr.label(default = "//:proof_tools"),
    "_toolchain": attr.label(default = "@hol_light//:toolchain"),
}

_LintInfo = provider(
    doc = "A library's direct declarations, for hol_lint_test.",
    fields = ["src", "deps", "objects", "implicit", "unread"],
)

def _repo_path(f):
    """The repository path of an input. Objects are built under <package>/_obj/."""
    package, sep, rest = f.short_path.partition("/_obj/")
    return package + "/" + rest if sep else f.short_path

def _manifest(ctx, files):
    """A file mapping each input's repository path to its execution path."""
    out = ctx.actions.declare_file(ctx.label.name + ".inputs")
    ctx.actions.write(out, "".join(["%s\t%s\n" % (_repo_path(f), f.path) for f in files]))
    return out

def _tool_files(ctx):
    return [ctx.file._actions, ctx.file._tree, ctx.file._serve] + ctx.files._batch + ctx.files._toolchain

def _env_file(ctx):
    return [f for f in ctx.files._toolchain if f.basename == "env.json"][0]

def _requirements(ctx):
    return {tag: "" for tag in ctx.attr.tags if tag.startswith("no-")}

def _run(ctx, mnemonic, args, inputs, outputs, progress, **kwargs):
    manifest = _manifest(ctx, inputs)
    ctx.actions.run(
        executable = "/usr/bin/python3",
        arguments = [ctx.file._actions.path, "--env", _env_file(ctx).path, "--inputs", manifest.path] + args,
        inputs = inputs + [manifest] + _tool_files(ctx),
        outputs = outputs,
        mnemonic = mnemonic,
        progress_message = progress,
        use_default_shell_env = True,
        **kwargs
    )

def _arch(ctx):
    return ctx.label.package

def _library_impl(ctx):
    return [
        DefaultInfo(files = depset([ctx.file.src])),
        HolLibInfo(
            files = depset([ctx.file.src] + ctx.files.data, transitive = [d[HolLibInfo].files for d in ctx.attr.deps]),
            objects = depset(ctx.files.objects, transitive = [d[HolLibInfo].objects for d in ctx.attr.deps]),
            src = ctx.file.src,
        ),
        _LintInfo(
            src = ctx.file.src,
            deps = [d[HolLibInfo].src for d in ctx.attr.deps],
            objects = ctx.files.objects,
            implicit = ctx.attr.implicit,
            unread = ctx.attr.unread,
        ),
    ]

hol_library = rule(
    implementation = _library_impl,
    doc = "One HOL Light source file and what loading it needs.",
    attrs = {
        "src": attr.label(allow_single_file = [".ml"], mandatory = True),
        "deps": attr.label_list(providers = [HolLibInfo], doc = "Files its needs/loadt lines load"),
        "objects": attr.label_list(allow_files = [".o", ".obj"], doc = "Objects it reads when it runs"),
        "data": attr.label_list(allow_files = True, doc = "Other repository files it reads"),
        "implicit": attr.string_list(doc = "Repository paths that s2n_proof adds whether or not the source names them"),
        "unread": attr.string_list(doc = "Repository paths the source names but doesn't load or read, for hol_lint_test"),
    },
)

def _object_impl(ctx):
    out = ctx.actions.declare_file("_obj/" + ctx.attr.target)
    _run(
        ctx,
        "S2nObject",
        ["object", "--arch", _arch(ctx), "--target", ctx.attr.target, "--out", out.path],
        ctx.files.srcs,
        [out],
        "Assembling %s/%s" % (_arch(ctx), ctx.attr.target),
    )
    return [DefaultInfo(files = depset([out]))]

s2n_object = rule(
    implementation = _object_impl,
    attrs = dict(_TOOLS, target = attr.string(mandatory = True), srcs = attr.label_list(allow_files = True)),
)

def _base_impl(ctx):
    out = ctx.actions.declare_directory("_hol/base")
    _run(
        ctx,
        "HolBase",
        ["base", "--arch", _arch(ctx), "--out", out.path],
        ctx.attr.lib[HolLibInfo].files.to_list(),
        [out],
        "Compiling the %s proof base" % _arch(ctx),
    )
    return [DefaultInfo(files = depset([out]))]

hol_base = rule(
    implementation = _base_impl,
    attrs = dict(_TOOLS, lib = attr.label(providers = [HolLibInfo], mandatory = True)),
)

def _plugin_impl(ctx):
    out = ctx.actions.declare_directory("_hol/%s.plugin" % ctx.attr.target)
    _run(
        ctx,
        "HolPlugin",
        ["plugin", "--arch", _arch(ctx), "--target", ctx.attr.target, "--base", ctx.file.base.path, "--out", out.path],
        ctx.attr.lib[HolLibInfo].files.to_list() + ctx.files._proof_tools,
        [out],
        "Compiling %s/%s" % (_arch(ctx), ctx.attr.target),
        execution_requirements = _requirements(ctx),
        tools = [ctx.file.base],
    )
    return [DefaultInfo(files = depset([out]))]

hol_plugin = rule(
    implementation = _plugin_impl,
    attrs = dict(
        _TOOLS,
        target = attr.string(mandatory = True),
        lib = attr.label(providers = [HolLibInfo], mandatory = True),
        base = attr.label(allow_single_file = True, mandatory = True),
    ),
)

def _proof_impl(ctx):
    log = ctx.actions.declare_file("_logs/%s.correct" % ctx.attr.target)
    lib = ctx.attr.lib[HolLibInfo]
    srcs = lib.files.to_list() + lib.objects.to_list()
    manifest = _manifest(ctx, srcs)

    # Startup arguments name the base, so a new base starts a new worker.
    # The per-request arguments go in a flag file.
    args = ctx.actions.args()
    args.add_all(["--plugin", ctx.file.plugin.path, "--inputs", manifest.path, "--log", log.path, "--target", _arch(ctx) + "/" + ctx.attr.target])
    args.use_param_file("@%s", use_always = True)
    args.set_param_file_format("multiline")
    requirements = {"supports-multiplex-workers": "1", "requires-worker-protocol": "json"}
    requirements.update(_requirements(ctx))
    ctx.actions.run(
        executable = ctx.file._worker,
        arguments = ["--base", ctx.file.base.path, "--env", _env_file(ctx).path, args],
        inputs = srcs + [manifest, ctx.file.plugin],
        tools = [ctx.file.base, ctx.file._tree] + ctx.files._batch + ctx.files._toolchain,
        outputs = [log],
        mnemonic = "HolProof",
        progress_message = "Checking %s/%s" % (_arch(ctx), ctx.attr.target),
        execution_requirements = requirements,
        use_default_shell_env = True,
    )
    return [DefaultInfo(files = depset([log]))]

hol_proof = rule(
    implementation = _proof_impl,
    attrs = dict(
        _TOOLS,
        target = attr.string(mandatory = True),
        lib = attr.label(providers = [HolLibInfo], mandatory = True),
        base = attr.label(allow_single_file = True, mandatory = True),
        plugin = attr.label(allow_single_file = True, mandatory = True),
    ),
)

def _inventory_impl(ctx):
    """tools/count-proofs.sh over every proof log: a full run's theorem
    inventory must match proofs/specifications.txt."""
    out = ctx.actions.declare_file("_logs/inventory.txt")
    logs = ctx.files.proofs
    ctx.actions.run_shell(
        command = "\n".join([
            "set -euo pipefail",
            "logs=$(mktemp -d)",
            "trap 'rm -rf \"$logs\"' EXIT",
            "for log in \"${@:4}\"; do dest=\"$logs/${log#*/_logs/}\"; mkdir -p \"$(dirname \"$dest\")\"; cp \"$log\" \"$dest\"; done",
            "\"$2\" \"$1\" \"$logs\" > \"$3\" || { tail -n 20 \"$3\" >&2; exit 1; }",
        ]),
        arguments = [_arch(ctx), ctx.file._count.path, out.path] + [f.path for f in logs],
        inputs = logs + [ctx.file._count, ctx.file.specifications],
        outputs = [out],
        mnemonic = "HolInventory",
        progress_message = "Checking the %s theorem inventory" % _arch(ctx),
    )
    return [DefaultInfo(files = depset([out]))]

hol_inventory = rule(
    implementation = _inventory_impl,
    attrs = {
        "proofs": attr.label_list(),
        "specifications": attr.label(allow_single_file = True, mandatory = True),
        "_count": attr.label(default = "//:tools/count-proofs.sh", allow_single_file = True),
    },
)

def _log_test_impl(ctx):
    exe = ctx.actions.declare_file(ctx.label.name + ".sh")

    # Proof checks are build actions, so that they run in the persistent
    # worker; a test action cannot. The log exists only if the proof passed.
    ctx.actions.write(exe, "#!/bin/sh\nexit 0\n", is_executable = True)
    return [DefaultInfo(executable = exe, runfiles = ctx.runfiles(files = ctx.files.log))]

log_test = rule(
    implementation = _log_test_impl,
    test = True,
    doc = "Passes when its log (a proof, inventory or make_check) builds, which `bazel test` then caches.",
    attrs = {"log": attr.label(mandatory = True)},
)

def _lint_impl(ctx):
    manifest = ctx.actions.declare_file(ctx.label.name + ".json")
    entries = []
    srcs = []
    for lib in ctx.attr.libs:
        info = lib[_LintInfo]
        srcs.append(info.src)
        entries.append({
            "label": str(lib.label),
            "src": info.src.short_path,
            "deps": [d.short_path for d in info.deps],
            "objects": [_repo_path(o) for o in info.objects],
            "implicit": info.implicit,
            "unread": info.unread,
        })
    ctx.actions.write(manifest, json.encode(entries))
    exe = ctx.actions.declare_file(ctx.label.name + ".sh")
    ctx.actions.write(exe, "#!/bin/sh\nexec /usr/bin/python3 %s --manifest %s\n" % (ctx.file._lint.short_path, manifest.short_path), is_executable = True)
    return [DefaultInfo(executable = exe, runfiles = ctx.runfiles(files = srcs + [manifest, ctx.file._lint]))]

hol_lint_test = rule(
    implementation = _lint_impl,
    test = True,
    doc = "Checks that each library's deps and objects match what its source loads and reads (tools/bazel/lint.py).",
    attrs = {
        "libs": attr.label_list(providers = [_LintInfo]),
        "_lint": attr.label(default = "//tools/bazel:lint.py", allow_single_file = True),
    },
)

# make_check's hol_light. Only checks that need it depend on it, so that the
# others build without HOLDIR set.
HOL_LIGHT = "@hol_light//:toolchain"

def _make_check_impl(ctx):
    log = ctx.actions.declare_file("_checks/%s" % ctx.label.name)
    outs = [ctx.actions.declare_file(o) for o in ctx.attr.outs]
    args = ["--out", log.path]
    for step in ctx.attr.steps:
        args += ["--step", step]
    for directory in ctx.attr.unchanged:
        args += ["--unchanged", directory]
    for name, f in zip(ctx.attr.outs, outs):
        args += ["--output", "%s/%s=%s" % (ctx.label.package, name, f.path)]
    srcs = depset(ctx.files.srcs, transitive = [lib[HolLibInfo].files for lib in ctx.attr.libs]).to_list()
    manifest = _manifest(ctx, srcs)
    toolchain = ctx.files.hol_light or ctx.files._host_tools
    env = [f for f in toolchain if f.basename == "env.json"][0]
    toolchain = toolchain + ctx.files.fingerprints
    ctx.actions.run(
        executable = "/usr/bin/python3",
        arguments = [ctx.file._make_check.path, "--env", env.path, "--inputs", manifest.path] + args,
        inputs = srcs + toolchain + [manifest, ctx.file._make_check, ctx.file._tree],
        outputs = [log] + outs,
        mnemonic = "MakeCheck",
        progress_message = "Checking %s" % ctx.label,
        use_default_shell_env = True,
    )
    return [DefaultInfo(files = depset(outs or [log]))]

make_check = rule(
    implementation = _make_check_impl,
    doc = "Runs Make steps in a tree of copies of srcs; its log exists only if they all pass.",
    attrs = {
        "steps": attr.string_list(mandatory = True, doc = "DIR:TARGET [VAR=VALUE...], run in order"),
        "srcs": attr.label_list(allow_files = True),
        "libs": attr.label_list(providers = [HolLibInfo], doc = "HOL Light libraries whose sources the steps read"),
        "outs": attr.string_list(doc = "Files the steps make, relative to this package, to keep as outputs"),
        "unchanged": attr.string_list(doc = "Directories whose input files the steps must leave as they are"),
        "hol_light": attr.label(doc = "HOL_LIGHT, to run with HOL Light's OCaml environment instead of only the host tools"),
        "fingerprints": attr.label_list(doc = "Other host tool fingerprints (host_tools.bzl) that the steps depend on"),
        "_make_check": attr.label(default = "//tools/bazel:make_check.py", allow_single_file = True),
        "_tree": attr.label(default = "//tools/bazel:tree.py", allow_single_file = True),
        "_host_tools": attr.label(default = "@host_tools//:toolchain"),
    },
)

def _sematest_impl(ctx):
    files = ctx.files.simulator + ctx.files.srcs
    entries = ["%s\t%s\n" % (_repo_path(f), f.short_path) for f in files]
    args = ["--simulator", _repo_path(ctx.file.simulator), "--seed", str(ctx.attr.seed), "--cases", str(ctx.attr.cases)]
    for key, value in sorted(ctx.attr.env.items()):
        args += ["--env", "%s=%s" % (key, value)]

    # External tools go in the tree under _tools/, named by the variable
    # that tells the executor where they are.
    tools = []
    for target, variable in ctx.attr.tools.items():
        f = target.files.to_list()[0]
        entries.append("_tools/%s\t%s\n" % (f.basename, f.short_path))
        args += ["--tool", "%s=_tools/%s" % (variable, f.basename)]
        tools.append(f)
    manifest = ctx.actions.declare_file(ctx.label.name + ".inputs")
    ctx.actions.write(manifest, "".join(entries))
    exe = ctx.actions.declare_file(ctx.label.name + ".sh")
    ctx.actions.write(exe, "#!/bin/sh\nexec /usr/bin/python3 %s --inputs %s %s\n" % (
        ctx.file._sematest.short_path,
        manifest.short_path,
        " ".join(args),
    ), is_executable = True)
    # The host tools' fingerprints are there only so that a new compiler or
    # emulator, which the executor runs, invalidates cached results.
    fingerprints = ctx.files._host_tools + ctx.files.fingerprints
    runfiles = ctx.runfiles(files = files + tools + fingerprints + [manifest, ctx.file._sematest, ctx.file._tree])
    return [DefaultInfo(executable = exe, runfiles = runfiles)]

sematest_test = rule(
    implementation = _sematest_impl,
    test = True,
    doc = """Cosimulates `cases` random instruction cases from `seed` (tools/bazel/sematest.py).

    The seed and case count fix the cases, so a result is a function of the
    inputs and Bazel can cache it, unlike `make sematest`'s timed campaign.""",
    attrs = {
        "simulator": attr.label(allow_single_file = True, mandatory = True),
        "srcs": attr.label_list(allow_files = True, doc = "The executor: tools/simulate-persistent and its files"),
        "seed": attr.int(mandatory = True, doc = "0: a random seed, for a timed campaign that finds new cases"),
        "cases": attr.int(mandatory = True),
        "env": attr.string_dict(doc = "Executor settings; paths are relative to the repository root"),
        "tools": attr.label_keyed_string_dict(allow_files = True, doc = "Tool binary -> the variable that names its path"),
        "fingerprints": attr.label_list(doc = "Other host tool fingerprints (host_tools.bzl) that the executor runs"),
        "_sematest": attr.label(default = "//tools/bazel:sematest.py", allow_single_file = True),
        "_tree": attr.label(default = "//tools/bazel:tree.py", allow_single_file = True),
        "_host_tools": attr.label(default = "@host_tools//:toolchain"),
    },
)

def _sail_check_impl(ctx):
    log = ctx.actions.declare_file("_checks/%s" % ctx.label.name)
    srcs = depset(ctx.files.srcs, transitive = [lib[HolLibInfo].files for lib in ctx.attr.libs]).to_list()
    manifest = _manifest(ctx, srcs)
    args = ["--inputs", manifest.path, "--out", log.path]
    if ctx.attr.suite:
        env = [f for f in ctx.files._hol_light if f.basename == "env.json"][0]
        args += ["--suite", ctx.attr.suite, "--env", env.path]
    else:
        args.append("--audit")
    outs = [ctx.actions.declare_file("_arm_base/" + name) for name in ctx.attr.base_outs]
    for f in ctx.files.base + outs:
        args += ["--base", f.path]
    ctx.actions.run(
        executable = "/usr/bin/python3",
        arguments = [ctx.file._sail_proof.path] + args,
        inputs = srcs + ctx.files.base + ctx.files._hol_light + [manifest, ctx.file._sail_proof, ctx.file._tree],
        outputs = [log] + outs,
        mnemonic = "SailProof",
        progress_message = "Checking %s" % ctx.label,
        use_default_shell_env = True,
    )
    return [DefaultInfo(files = depset(outs or [log]))]

sail_check = rule(
    implementation = _sail_check_impl,
    doc = "Checks a Sail/HOL proof suite, or audits them all (tools/bazel/sail_proof.py).",
    attrs = {
        "suite": attr.string(doc = "A suite in tools/sail/statements/, or arm-base; empty for the audit"),
        "srcs": attr.label_list(allow_files = True),
        "libs": attr.label_list(providers = [HolLibInfo], doc = "s2n-bignum HOL Light libraries that the suite loads"),
        "base": attr.label_list(allow_files = True, doc = "The compiled arm-base, for an Arm suite"),
        "base_outs": attr.string_list(doc = "For arm-base: the files of the compiled module"),
        "_sail_proof": attr.label(default = "//tools/bazel:sail_proof.py", allow_single_file = True),
        "_tree": attr.label(default = "//tools/bazel:tree.py", allow_single_file = True),
        "_hol_light": attr.label(default = "@hol_light//:toolchain"),
    },
)

# Macros for the BUILD files.

def make_test(name, steps, srcs, unchanged = [], cpu = None, hol_light = False, libs = [], tags = []):
    """A test that passes when the Make steps pass. cpu limits it to hosts
    of that @platforms//cpu, as for steps that run natively assembled code.
    hol_light runs the steps in HOL Light's environment, with the sources
    of libs."""
    compatible = ["@platforms//cpu:" + cpu] if cpu else []
    make_check(name = name + ".log", steps = steps, srcs = srcs, unchanged = unchanged, hol_light = HOL_LIGHT if hol_light else None,
               libs = libs, target_compatible_with = compatible, tags = tags)
    log_test(name = name, log = ":%s.log" % name, target_compatible_with = compatible, tags = tags)


def sematest_shards(name, simulator, srcs, shards, cases, cpu, env = {}, tools = {}, fingerprints = [], tags = []):
    """`shards` tests <name>/<seed> of `cases` cases each, the test_suite
    <name>, and <name>_explore, the random campaign (see s2n_sematest).
    With tags = ["manual"], the shards run only through the test_suite."""
    compatible = ["@platforms//cpu:" + cpu]
    common = dict(
        simulator = simulator,
        srcs = srcs,
        env = env,
        tools = tools,
        fingerprints = fingerprints,
        target_compatible_with = compatible,
    )
    tests = []
    for seed in range(1, shards + 1):
        shard = "%s/%d" % (name, seed)
        sematest_test(name = shard, seed = seed, cases = cases, tags = ["sematest"] + tags, timeout = "eternal", **common)
        tests.append(":" + shard)
    native.test_suite(name = name, tests = tests, tags = tags)

    # The fixed shards never find new cases. This finds them, as `make
    # sematest` does: a 40-minute campaign from a random seed, never cached.
    sematest_test(name = name + "_explore", seed = 0, cases = 0, tags = ["external", "manual"], timeout = "eternal", **common)

def s2n_sematest(cpu, executor, shards, cases, srcs = [], objects = []):
    """Builds proofs/simulator.native and cosimulates it in `shards` tests,
    sematest/<seed>, of `cases` cases each; :sematest runs them all, and
    :sematest_explore runs a random campaign.

    executor: this architecture's files that tools/simulate-persistent runs.
    srcs: other Make prerequisites of the simulator.
    objects: objects the simulator reads when it starts.
    Like `make sematest`, the tests run natively, on hosts of `cpu`."""
    arch = native.package_name()
    make_check(
        name = "simulator",
        hol_light = HOL_LIGHT,
        libs = [":lib/proofs/simulator"],
        srcs = srcs + [
            ":Makefile",
            "//:include/s2n-bignum.h",
            "//:proof_tools",
            "//:tools/proof_batch/proofs.mk",
        ],
        steps = [arch + ":proofs/simulator.native"],
        outs = ["proofs/simulator.native"],
    )
    sematest_shards(
        name = "sematest",
        simulator = ":simulator",
        srcs = executor + objects + ["//:tools/simulate-persistent"],
        shards = shards,
        cases = cases,
        cpu = cpu,
    )

def _proof_source(target):
    """Mirrors proof_source in tools/proof_batch/run.py."""
    top, _, rest = target.partition("/")
    if top in ("proofs", "tutorial"):
        return target + ".ml"
    return "proofs/" + target.split("/")[-1] + ".ml"

def s2n_objects(srcs, suffixes = [".o"]):
    """One s2n_object per assembly source and suffix, named obj/<path>.

    Objects are only built when a proof needs them."""
    for src in srcs:
        for suffix in suffixes:
            target = src[:-len(".S")] + suffix
            s2n_object(
                name = "obj/" + target,
                target = target,
                srcs = [src, ":Makefile", "//:tools/proof_batch/proofs.mk", "//:asm_headers"],
                # Not part of //...: most objects are never read by a proof.
                tags = ["manual"],
            )

# x86 proofs also check the Windows ABI variant, <name>.obj.
_OBJECT_SUFFIXES = {"x86": [".o", ".obj"]}

def s2n_proof(target, deps = [], objects = None, data = [], tags = []):
    """Check the Make proof target <target>.correct of this architecture.

    deps: libraries that the proof's needs/loadt lines load, other than the
        base. Name another proof's file as ":lib/proofs/<name>".
    objects: objects it reads. By default, if <target>.S exists, its
        objects: <target>.o, and on x86 also <target>.obj."""
    src = _proof_source(target)
    lib = "lib/" + src[:-len(".ml")]
    default_suffixes = _OBJECT_SUFFIXES.get(native.package_name(), [".o"])
    has_source_default = objects == None and native.glob([target + ".S"], allow_empty = True)
    if objects == None:
        objects = [":obj/" + target + suffix for suffix in default_suffixes] if has_source_default else []
    if not native.existing_rule(lib):
        implicit = [native.package_name() + "/proofs/base.ml"]
        if has_source_default:
            implicit += [native.package_name() + "/" + target + suffix for suffix in default_suffixes]
        hol_library(name = lib, src = src, deps = [":lib/proofs/base"] + deps, objects = objects, data = data, implicit = implicit)
    hol_plugin(name = target + ".plugin", target = target, lib = ":" + lib, base = ":base", tags = tags)
    hol_proof(name = target + ".log", target = target, lib = ":" + lib, base = ":base", plugin = ":%s.plugin" % target, tags = tags)
    log_test(name = target, log = ":%s.log" % target, tags = tags)

def hol_lint_all():
    """A hol_lint_test, :lint, over every hol_library in this package. Call it last."""
    hol_lint_test(name = "lint", libs = sorted([":" + r["name"] for r in native.existing_rules().values() if r["kind"] == "hol_library"]))

def s2n_proof_suite():
    """The base, the theorem inventory of every s2n_proof in this package,
    :lint, and :proofs, a test_suite of every proof and the inventory.
    Call it last."""
    hol_base(name = "base", lib = ":lib/proofs/base")
    rules = native.existing_rules().values()
    logs = sorted([":" + r["name"] for r in rules if r["kind"] == "hol_proof"])
    tests = sorted([":" + r["name"] for r in rules if r["kind"] == "log_test"])
    hol_inventory(name = "inventory.txt", proofs = logs, specifications = ":proofs/specifications.txt")
    log_test(name = "inventory", log = ":inventory.txt")
    native.test_suite(name = "proofs", tests = tests + [":inventory"])
    hol_lint_all()

def sail_suites():
    """The Sail/HOL proof checks of tools/sail/ci/check.py's `proofs`
    command: a test per suite in statements/, which sees only its own
    driver, statements and model, and :audit, which checks the whole
    model set and every proof source. :proofs runs them all."""
    suites = [f[len("statements/"):-len(".txt")] for f in native.glob(["statements/*.txt"])]
    drivers = ["proofs/%s.ml" % s for s in suites]
    common = ["check-proof.sh", "ci/check.py"] + native.glob(["scripts/*.py"])
    helpers = native.glob(["proofs/*.ml"], exclude = drivers)
    sail_check(
        name = "audit.log",
        srcs = common + drivers + helpers + native.glob(["generated/**", "statements/*.txt"]),
        libs = ["//arm:lib/proofs/instruction", "//riscv:lib/proofs/instruction", "//x86:lib/proofs/x86"],
    )
    log_test(name = "audit", log = ":audit.log")
    sail_check(
        name = "arm-base",
        suite = "arm-base",
        srcs = ["check-proof.sh"],
        libs = ["//arm:lib/proofs/base"],
        base_outs = ["arm_common_base.cmx", "arm_common_base.cmi", "arm_common_base.o"],
    )
    tests = [":audit"]
    for suite in suites:
        models = ["generated/rv32.ml", "generated/rv32-control.ml"] if suite == "rv32" else ["generated/%s.ml" % suite]
        if suite.startswith("arm-"):
            libs, base = [], [":arm-base"]
        elif suite == "rv32":
            libs, base = ["//riscv:lib/proofs/base"], []
        else:
            libs, base = ["//x86:lib/proofs/base", "//x86:lib/proofs/aes"], []
        sail_check(
            name = suite + ".log",
            suite = suite,
            srcs = common + helpers + models + ["proofs/%s.ml" % suite, "statements/%s.txt" % suite],
            libs = libs,
            base = base,
        )
        log_test(name = suite, log = ":%s.log" % suite)
        tests.append(":" + suite)
    native.test_suite(name = "proofs", tests = tests)
