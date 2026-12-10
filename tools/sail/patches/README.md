# Sail frontend patch

A patch to the pinned Sail compiler, applied before it is built. It
makes Sail's optional elaboration use the plugin's fixed numeric rules,
and makes an unknown Z3 answer stop export, so that a slow or different
Z3 cannot change the exported models. Details:
[docs/FRONTEND-PATCH.md](../docs/FRONTEND-PATCH.md).

```text
patches/
└── deterministic-frontend.patch  the patch, against SAIL_COMMIT
                                  in ci/versions.env
```
