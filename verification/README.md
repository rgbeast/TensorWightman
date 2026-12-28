# Verification

## Reproduce the proof check

Use [Lean 4.35.0](../lean-toolchain) at commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, [Mathlib](../lake-manifest.json) at `56a005855ea17e0b0958f73ec801ae140b0a1679` and Python 3.10 or newer. From a clean checkout, run the following commands at the package root.

```sh
lake exe cache get
python3 -B verification/verify.py --match
```

The default layout uses Lean on `PATH` and the existing Lake dependency checkouts under `.lake/packages`. The cache command prepares the pinned dependency objects and requires network access. The verifier makes no downloads. A conventional `lake build TensorWightman` prepares the library for use by clients. The verifier checks a separate, sequential compilation.

For a prepared installation use `python3 -B verification/verify.py --lean-env DIR --match`. The directory must contain `toolchain/bin/lean` and a Git checkout `mathlib4/` with compiled objects under `.lake/build/lib/lean` and dependencies under `.lake/packages`. The driver reads those objects directly. It makes no checkout, copy or change to the prepared dependencies. The environment variable `LEAN_ENV` also selects this layout. Pass `--lake-deps` to prefer the package's own dependency directory.

* The default run compiles every module in dependency order. Temporary files, compiler objects and per-module checkpoints stay under `.lake/verify`.
* `--resume` reuses local checkpoints when the source, dependency keys and every output part agree. Use this only for a trusted work directory. Replay and examples are always rerun during a complete check.
* `--through compile` stops after compilation. `--through kernel` also checks the proofs and skips the examples.
* `--match` compares the complete result and SHA-256 input digest with [checks.txt](checks.txt). A mismatch fails the run.
* `--save` updates [checks.txt](checks.txt) after a complete successful run.

## What is checked

1. [build.py](build.py) traverses the public import graph from [TensorWightman.lean](../TensorWightman.lean). It rejects unreachable files, unexpected imports, unpinned revisions, a different Lean commit or changes to tracked dependency sources. It sets the Lean search path explicitly and builds one module at a time.
2. [Replay.lean](Replay.lean) reads the exported, server and private parts of each compiled module. Lean 4.35 can represent a theorem by its statement in the exported interface. The independent check reads the private declarations to obtain the proof terms. It rejects project axioms, unfinished declarations and conflicting duplicate names. A repeated name must have the same complete constant information, including the proof body.
3. The initial kernel environment imports the external dependencies at private level. No project constant may already occur there. The verifier checks that each named endpoint is a theorem, then calls `Lean.Kernel.Environment.replay` on the safe local declarations.
4. The verifier traverses all types and values reachable from **every** safe declaration in the checked kernel environment. It rejects missing dependencies and allows only `propext`, `Classical.choice` and `Quot.sound` as axioms. Unsafe or partial project declarations are excluded and must be absent from this closure.
5. Each proof path is checked against the replayed project declarations. Traversal may stop at the initial environment for these path checks because those imported declarations cannot depend on the new ones. The separate axiom pass crosses this boundary.
6. [verify.py](verify.py) elaborates each [example](../examples) in a separate process against the public package and compares the input digest before and after verification. The digest covers all library and example sources, the toolchain, Lake configuration and manifest, and the three verifier sources.

The [report](checks.txt) covers 299 library modules including the root, 9,032 safe declarations of which 6,438 are theorems, and ten usage examples. The explicit list contains 901 named theorems. There are 121 groups of dependency requirements. Each group names a target theorem and the declarations it must use directly or transitively.

| Subject | Groups | Examples of dependencies checked |
| --- | ---: | --- |
| Reconstruction | 27 | Joint recovery, operator fields and spectral tests |
| Scalar comparison | 21 | Basepoint integral, pointwise support and Fourier transport |
| Analytic boundary | 22 | One-ray limit, spectral support and uniqueness |
| Limits | 27 | Balanced recovery, increasing orders, finite estimates and cluster tests |
| Constraints | 10 | Extension of dense values, finite feasibility, rational trials and interpolation |
| Fixed insertions | 1 | Pinned limits and injectivity of the anchored analytic germ |
| Local data | 13 | Borel projections, overlapping species, fixed profiles and reflected tests |

All groups use the same replayed environment. A path check verifies occurrence in the transitive proof dependencies. The mathematical statement and the adequacy of its hypotheses must still be reviewed.

The report counts Lean declarations, including auxiliary lemmas and generated entries. The named theorem count is the size of the explicit list in the verifier. It does not count independent research discoveries.

## Trust and reproducibility

The replay uses the same Lean kernel as the compiler. Lean and the resolved external dependencies remain part of the trusted environment. The manifest pins versions, while the driver does not re-audit arbitrary changes inside existing dependency checkouts. For stronger isolation, use a fresh checkout with the pinned dependencies. The report uses the Lean version and commit and omits architecture-specific parts of the compiler banner. The source digest covers bytes and relative paths. It excludes documentation, the PDF, Git history and the separate scalar comparison.

For an archive check, extract the tracked tree into an empty directory and run the commands above in it. Only external dependencies can be reused to check a clean library build. The library has no dependency on a sibling PC-141 directory, unpublished Lean modules, a generated source tree or a network service at proof-checking time.

## Optional comparison

The [scalar comparison](../comparison/README.md) has its own source manifest, checker and [report](../comparison/checks.txt). After the library check, `python3 -B comparison/check.py --fetch --resume --match` reuses the verified library objects in this checkout. The comparison has no effect on the library's axiom closure.
