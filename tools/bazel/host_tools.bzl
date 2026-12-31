"""Host tools that make_check and sematest_test run: by default the C
compilers, assemblers and binutils.

Like hol_light, these are not hermetic. Their versions are fingerprinted
instead, as an input of every make_check, so a new compiler invalidates
cached results.
"""

_PATH = "/usr/local/bin:/usr/bin:/bin"

_FINGERPRINT = r"""
uname -sm
for t in %s; do
  if command -v $t >/dev/null; then echo "$t: $($t --version 2>&1 | head -1)"; else echo "$t: none"; fi
done
"""

def _host_tools_impl(ctx):
    env = {"PATH": _PATH, "LC_ALL": "C"}
    ctx.file("env.json", json.encode_indent(env))
    fingerprint = ctx.execute(["bash", "-c", _FINGERPRINT % " ".join(ctx.attr.tools)], environment = env)
    if fingerprint.return_code:
        fail("Could not fingerprint the host tools: %s" % fingerprint.stderr)
    ctx.file("fingerprint.txt", fingerprint.stdout)
    ctx.file("BUILD.bazel", """
filegroup(
    name = "toolchain",
    srcs = ["env.json", "fingerprint.txt"],
    visibility = ["//visibility:public"],
)
""")

host_tools = repository_rule(
    implementation = _host_tools_impl,
    attrs = {"tools": attr.string_list(default = ["make", "cc", "gcc", "clang", "as", "ar", "objdump", "valgrind"])},
    environ = ["PATH"],
    local = True,
)
