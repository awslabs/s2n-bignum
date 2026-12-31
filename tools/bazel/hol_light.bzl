"""The HOL Light checkout and OCaml switch that proof actions use.

HOLDIR is outside Bazel's control, so it is not hermetic. Instead its
identity is a fingerprint, an input of every HOL action: the HOL Light
commit, the digests of the build products that compilation and linking
read, and the versions of the OCaml tools. Rebuilding HOLDIR or switching
compilers therefore invalidates every cached compile and proof result.
"""

_FINGERPRINT = r"""
set -euo pipefail
cd "$HOLDIR"
git rev-parse HEAD 2>/dev/null || echo "no-git"
sha256sum hol.sh inline_load.ml hol_lib.cmxa hol_lib.a *.cmi *.cmx 2>/dev/null | LC_ALL=C sort -k2
./hol.sh -pp
ocamlfind ocamlopt -version
ocamlfind list 2>/dev/null | grep -E '^(zarith|camlp5|num) ' || true
for t in as cc aarch64-linux-gnu-as x86_64-linux-gnu-as; do command -v $t && $t --version | head -1; done 2>/dev/null || true
"""

def _hol_light_impl(ctx):
    holdir = ctx.getenv("HOLDIR")
    if not holdir:
        fail("Set HOLDIR to a HOL Light checkout built with HOLLIGHT_USE_MODULE=1 (see tools/bazel/README.md)")
    for name in ("hol_lib.cmxa", "hol.sh"):
        ctx.watch(holdir + "/" + name)

    # The OCaml environment of the switch that built HOL Light, as run.py selects it.
    switch = holdir + "/_opam"
    env_cmd = "opam env --switch '%s' --set-switch --shell=sh" % holdir if ctx.path(switch).exists else "true"
    result = ctx.execute(["bash", "-c", "set -e; eval \"$(%s)\"; env -0" % env_cmd])
    if result.return_code:
        fail("Could not read the OCaml environment of %s: %s" % (holdir, result.stderr))
    env = {}
    for entry in result.stdout.split("\0"):
        key, sep, value = entry.partition("=")
        if sep and key.startswith(("OPAM", "OCAML", "CAML")) and key != "OPAM_LAST_ENV":
            env[key] = value

    # env.json is an input of every action, so PATH holds only what they
    # run: the switch, the system and the cross assemblers.
    path = [p for p in [env.get("OPAM_SWITCH_PREFIX", "") + "/bin"] if p != "/bin"]
    for tool in ("aarch64-linux-gnu-as", "x86_64-linux-gnu-as"):
        found = ctx.which(tool)
        if found and str(found.dirname) not in path:
            path.append(str(found.dirname))
    env["PATH"] = ":".join(path + ["/usr/local/bin", "/usr/bin", "/bin"])
    if ctx.getenv("LIBRARY_PATH"):
        env["LIBRARY_PATH"] = ctx.getenv("LIBRARY_PATH")
    env["HOLDIR"] = holdir
    env["HOLLIGHT_DIR"] = holdir
    ctx.file("env.json", json.encode_indent(env))

    fingerprint = ctx.execute(["bash", "-c", _FINGERPRINT], environment = env)
    if fingerprint.return_code:
        fail("Could not fingerprint %s: %s" % (holdir, fingerprint.stderr))
    ctx.file("fingerprint.txt", fingerprint.stdout)
    ctx.file("BUILD.bazel", """
filegroup(
    name = "toolchain",
    srcs = ["env.json", "fingerprint.txt"],
    visibility = ["//visibility:public"],
)
""")

hol_light = repository_rule(
    implementation = _hol_light_impl,
    environ = ["HOLDIR", "PATH", "LIBRARY_PATH"],
    local = True,
)
