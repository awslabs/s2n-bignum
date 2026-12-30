"""Rules that check s2n-bignum's HOL Light proofs with Bazel.

Each action runs in a private directory tree that holds only its declared
inputs, at their repository paths (tools/bazel/actions.py). A proof that
reads a repository file its target does not declare therefore fails
instead of silently missing a dependency. The generator
(tools/bazel/gen_build.py) only has to over-approximate the inputs.

The steps themselves are those of `make fork-proofs`
(tools/proof_batch): objects come from the architecture Makefile, the base
and plugins from compiler.py, and the proof runs fork from a base that is
initialized once per worker process.
"""

_TOOLS = {
    "_actions": attr.label(default = "//tools/bazel:actions.py", allow_single_file = True),
    "_worker": attr.label(default = "//tools/bazel:proof_worker.py", allow_single_file = True),
    "_tree": attr.label(default = "//tools/bazel:tree.py", allow_single_file = True),
    "_serve": attr.label(default = "//tools/bazel:serve.ml", allow_single_file = True),
    "_batch": attr.label_list(default = [
        "//:tools/proof_batch/compiler.py",
        "//:tools/proof_batch/runner.py",
        "//:tools/proof_batch/export_opens.ml",
        "//:tools/proof_batch/worker.ml",
    ], allow_files = True),
    "_toolchain": attr.label(default = "@hol_light//:toolchain"),
}

def _repo_path(f):
    """The repository path of a source file or of a generated file that this
    package places under _obj/, _hol/ or _logs/."""
    path = f.short_path
    for prefix in ("_obj/",):
        if path.startswith(prefix):
            return path[len(prefix):]
    return path

def _manifest(ctx, files):
    """A file mapping each input's repository path to its execution path."""
    out = ctx.actions.declare_file(ctx.label.name + ".inputs")
    ctx.actions.write(out, "".join(["%s\t%s\n" % (_repo_path(f), f.path) for f in files]))
    return out

def _tool_files(ctx):
    return [ctx.file._actions, ctx.file._tree, ctx.file._serve] + ctx.files._batch + ctx.files._toolchain

def _env_file(ctx):
    return [f for f in ctx.files._toolchain if f.basename == "env.json"][0]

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

def _object_impl(ctx):
    out = ctx.actions.declare_file("_obj/%s/%s" % (ctx.attr.arch, ctx.attr.target))
    _run(
        ctx,
        "S2nObject",
        ["object", "--arch", ctx.attr.arch, "--target", ctx.attr.target, "--out", out.path],
        ctx.files.srcs,
        [out],
        "Assembling %s/%s" % (ctx.attr.arch, ctx.attr.target),
    )
    return [DefaultInfo(files = depset([out]))]

s2n_object = rule(
    implementation = _object_impl,
    attrs = dict(_TOOLS, arch = attr.string(mandatory = True), target = attr.string(mandatory = True), srcs = attr.label_list(allow_files = True)),
)

def _base_impl(ctx):
    out = ctx.actions.declare_directory("_hol/%s/base" % ctx.attr.arch)
    _run(
        ctx,
        "HolBase",
        ["base", "--arch", ctx.attr.arch, "--out", out.path],
        ctx.files.srcs,
        [out],
        "Compiling the %s proof base" % ctx.attr.arch,
    )
    return [DefaultInfo(files = depset([out]))]

hol_base = rule(
    implementation = _base_impl,
    attrs = dict(_TOOLS, arch = attr.string(mandatory = True), srcs = attr.label_list(allow_files = True)),
)

def _plugin_impl(ctx):
    out = ctx.actions.declare_directory("_hol/%s/%s.plugin" % (ctx.attr.arch, ctx.attr.target))
    _run(
        ctx,
        "HolPlugin",
        ["plugin", "--arch", ctx.attr.arch, "--target", ctx.attr.target, "--base", ctx.file.base.path, "--out", out.path],
        ctx.files.srcs,
        [out],
        "Compiling %s/%s" % (ctx.attr.arch, ctx.attr.target),
        execution_requirements = {tag: "" for tag in ctx.attr.tags if tag.startswith("no-")},
        tools = [ctx.file.base],
    )
    return [DefaultInfo(files = depset([out]))]

hol_plugin = rule(
    implementation = _plugin_impl,
    attrs = dict(_TOOLS, arch = attr.string(mandatory = True), target = attr.string(mandatory = True), base = attr.label(allow_single_file = True), srcs = attr.label_list(allow_files = True)),
)

def _proof_impl(ctx):
    log = ctx.actions.declare_file("_logs/%s/%s" % (ctx.attr.arch, ctx.attr.target))
    manifest = _manifest(ctx, ctx.files.srcs)

    # Startup arguments name the base, so a new base starts a new worker.
    # The per-request arguments go in a flag file.
    args = ctx.actions.args()
    args.add_all(["--plugin", ctx.file.plugin.path, "--inputs", manifest.path, "--log", log.path, "--target", ctx.attr.arch + "/" + ctx.attr.target])
    args.use_param_file("@%s", use_always = True)
    args.set_param_file_format("multiline")
    requirements = {"supports-multiplex-workers": "1", "requires-worker-protocol": "json"}
    requirements.update({tag: "" for tag in ctx.attr.tags if tag.startswith("no-")})
    ctx.actions.run(
        executable = ctx.file._worker,
        arguments = ["--base", ctx.file.base.path, "--env", _env_file(ctx).path, args],
        inputs = ctx.files.srcs + [manifest, ctx.file.plugin],
        tools = [ctx.file.base, ctx.file._tree] + ctx.files._batch + ctx.files._toolchain,
        outputs = [log],
        mnemonic = "HolProof",
        progress_message = "Checking %s/%s" % (ctx.attr.arch, ctx.attr.target),
        execution_requirements = requirements,
        use_default_shell_env = True,
    )
    return [DefaultInfo(files = depset([log]))]

hol_proof = rule(
    implementation = _proof_impl,
    attrs = dict(_TOOLS, arch = attr.string(mandatory = True), target = attr.string(mandatory = True), base = attr.label(allow_single_file = True), plugin = attr.label(allow_single_file = True), srcs = attr.label_list(allow_files = True)),
)

def _inventory_impl(ctx):
    """tools/count-proofs.sh over every proof log: the full run's theorem
    inventory must match proofs/specifications.txt."""
    out = ctx.actions.declare_file("_logs/%s/inventory.txt" % ctx.attr.arch)
    logs = ctx.files.proofs
    ctx.actions.run_shell(
        command = "\n".join([
            "set -euo pipefail",
            "logs=$(mktemp -d)",
            "trap 'rm -rf \"$logs\"' EXIT",
            "for log in \"${@:4}\"; do dest=\"$logs/${log#*/_logs/$1/}\"; mkdir -p \"$(dirname \"$dest\")\"; cp \"$log\" \"$dest\"; done",
            "\"$2\" \"$1\" \"$logs\" > \"$3\" || { tail -n 20 \"$3\" >&2; exit 1; }",
        ]),
        arguments = [ctx.attr.arch, ctx.file._count.path, out.path] + [f.path for f in logs],
        inputs = logs + [ctx.file._count, ctx.file.specifications],
        outputs = [out],
        mnemonic = "HolInventory",
        progress_message = "Checking the %s theorem inventory" % ctx.attr.arch,
    )
    return [DefaultInfo(files = depset([out]))]

hol_inventory = rule(
    implementation = _inventory_impl,
    attrs = {
        "arch": attr.string(mandatory = True),
        "proofs": attr.label_list(),
        "specifications": attr.label(allow_single_file = True),
        "_count": attr.label(default = "//:tools/count-proofs.sh", allow_single_file = True),
    },
)
