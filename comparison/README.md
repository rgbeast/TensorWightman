# Comparing scalar Wightman records

For one Hermitian scalar in three spatial dimensions, the [internal time-first formulation](../SCALAR.md) is equivalent to both upstream Wightman distribution records. These files use the actual OSReconstruction definitions. The conversion preserves the values on every test, including order zero. See Section 9 of the [paper](../paper.pdf).

This optional code imports TensorWightman. The library itself builds without this directory or the external comparison sources.

## What has been proved here

| Statement | Precise interface |
|---|---|
| Equivalence of the independent comparator record and the subtype of scalar distribution families satisfying our time-first axioms | [ScalarBridge.equiv](OSComparison.lean#L179) and its two value identities. The imported record is [Wightman 3](https://github.com/xiyin137/OSreconstruction/blob/cf0904e34a7c146a9f312f601e3707dca4a87697/os-reconstruction/verification/comparator/Definitions.lean#L198-L214). |
| The same equivalence starting with the production type | [Production.unbundle](OSProduction.lean#L22) and [Production.equiv](OSProduction.lean#L28) compose the upstream [inverse record maps](https://github.com/xiyin137/OSreconstruction/blob/cf0904e34a7c146a9f312f601e3707dca4a87697/os-reconstruction/verification/comparator/WightmanBridge.lean#L76-L131) with the preceding equivalence. The input is the actual [WightmanFunctions 3](https://github.com/xiyin137/OSreconstruction/blob/cf0904e34a7c146a9f312f601e3707dca4a87697/os-reconstruction/OSReconstruction/Specification/Wightman.lean). |
| Exact image of both maps after changing coordinates | [ScalarBridge.exact_range](OSComparison.lean#L207) and [Production.exact_range](OSProduction.lean#L54). Every admissible one-species rank-zero hierarchy is hit with equality on all component distributions. [Production.values](OSProduction.lean#L40) recovers the input after the coordinate round trip. |
| Operator consequences | [Production.operators](OSProduction.lean#L50) gives a common-domain realization of the converted hierarchy. [Production.distributions](OSProduction.lean#L46) gives the ordinary input of the tensor library, hence also its uniqueness, tube and data-determination theorems. |
| Composition with a Euclidean theorem | [forward](OSComparison.lean#L226), [forward_osii](OSComparison.lean#L236) and [reverse](OSComparison.lean#L246) are implications. Their first premises are the actual comparator propositions. |

In symbols, write $T(W)$ for forming the scalar tuple family after moving time to the last coordinate. For the production record $Z$, $T(Z.W)$ satisfies all six component conditions. Conversely, for any component family $D$ at this rank,

$$
 \operatorname{WightmanAxioms}(D)
 \quad\Longleftrightarrow\quad
 \exists Z:\mathrm{WightmanFunctions}\ 3,\quad T(Z.W)=D .
$$

The proofs give an equivalence of Lean records. Both value identities reduce to equality by computation before the coordinate change. The resulting Hilbert-space isomorphism statement belongs to our cyclic reconstruction. The upstream, separately defined [WightmanQFT](https://github.com/xiyin137/OSreconstruction/blob/cf0904e34a7c146a9f312f601e3707dca4a87697/os-reconstruction/OSReconstruction/Wightman/WightmanAxioms.lean#L117-L160) record has a different operator interface. No equivalence to that operator record is asserted.

## Checks where conventions can change the theorem

1. **Metric and time order.** The time-first scalar square is $-t^2+|\mathbf x|^2$. [metric_square](OSComparison.lean#L30) identifies it with the comparator's matrix convention. [direction](OSComparison.lean#L39) and [literal](OSComparison.lean#L49) check the direction set and the domain. The comparator's [absolute tube](https://github.com/xiyin137/OSreconstruction/blob/cf0904e34a7c146a9f312f601e3707dca4a87697/os-reconstruction/verification/comparator/Definitions.lean#L69-L84) includes the initial step from zero. For $n>0$ this is a proper restriction of the domain defined only by successive differences. Our [difference-tube result](../TensorWightman/ScalarComparison.lean#L115) uses spectral support to obtain the larger domain separately.
2. **Reduction and Fourier sign.** The common basepoint is integrated over, with successive differences accumulated from the first field. The comparator describes the reduced Schwartz test by a pointwise relation. [basepoint](OSComparison.lean#L59), [frequency](OSComparison.lean#L69) and [spectrum](OSComparison.lean#L72) identify the actual functions and the quantifiers on the tests. The support test uses pointwise vanishing on the cone. A smooth test can vanish on the cone even though its closed support meets the boundary. See [the scalar guide](../SCALAR.md) for the separate proof relating these tests to the compact support convention of the library.
3. **Analyticity.** The comparator asks for holomorphy, polynomial growth in real coordinates uniform on each compact set of imaginary heights, and a weak Schwartz boundary limit along each permitted direction. We check this exact property in [analytic](OSComparison.lean#L90). Its redundancy *given reduced spectral support* is a theorem of [TensorWightman](../TensorWightman/ScalarComparison.lean#L120). This is why the inverse record map can construct an analytic witness. Dropping spectral support while keeping compact-height bounds alone is unjustified.
4. **Algebra and positivity.** [product_iff](OSComparison.lean#L97) and [starred_iff](OSComparison.lean#L105) identify the relational products and their reversal and conjugation. The finite-support cutoff for the Borchers sequence and the real-part positivity condition are checked in [positive](OSComparison.lean#L113). In our six-condition formulation Hermiticity follows from full joint complex positivity. In the comparator it is a separate field. No change of statistics occurs.
5. **Remaining quantifiers.** [cluster](OSComparison.lean#L125) checks the purely spatial cluster assertion with an arbitrary translated test and a uniform radius, [lorentz](OSComparison.lean#L138) handles the inverse Lorentz pullback, and [locality](OSComparison.lean#L144) handles the adjacent exchange on the nonzero set of the test. The equivalence to the real spacelike-ray, compact-locality and full component conventions is [components_iff](../TensorWightman/TimeFirstAxioms.lean#L147).

## What a literal Wick pairing forces

The [comparator Wick equation](https://github.com/xiyin137/OSreconstruction/blob/cf0904e34a7c146a9f312f601e3707dca4a87697/os-reconstruction/verification/comparator/Definitions.lean#L352-L364) quantifies over a globally defined function holomorphic on the forward tube. Its Euclidean integral ranges over all configurations, including ones outside the ordered chamber. Its boundary condition by itself does not explicitly require integrability. In Lean an integral that is not defined in the intended sense can be zero by definition. [Ohta, Theorems IV.2–3](https://arxiv.org/abs/2612.40437) analyzes this subtlety for the October Yang–Mills problem with holomorphy in time and no comparable spatial requirement. Here we check the OSReconstruction formulation directly.

**Local proof.** Let $U$ be any nonempty open patch with positive, strictly increasing Euclidean times. Suppose two Wick pairings at order $n$ use kernels $F,G$ and their Schwinger values agree on all compact smooth tests supported inside $U$. No linearity, continuity or positivity of the two families is needed at this step. The tests belong to the required zero-diagonal subspace because every derivative vanishes outside the test support. The pullbacks of $F,G$ are continuous on this patch, so both products are integrable. Vanishing against the real smooth tests implies equality almost everywhere on $U$, hence everywhere there by continuity. The rotated real subspace spans the complex space over $\mathbb C$. Holomorphic uniqueness extends equality to the forward tube. The two boundary integrals now have identical integrands for each positive height on an admissible ray, so their stipulated limits agree at this order.

The checks in [patch_integrable](OSBoundary.lean#L84), [separated_ext](OSBoundary.lean#L100) and [paired_patch_unique](OSBoundary.lean#L169) use the original zero-diagonal test type, including the empty arity. [wick_unique_of_pair](OSBoundary.lean#L180) gives the uniqueness part of the OS II forward target in three spatial dimensions with **arbitrary** competing families. This last part was already a conclusion of the [upstream theorem](https://github.com/xiyin137/OSreconstruction/blob/cf0904e34a7c146a9f312f601e3707dca4a87697/os-reconstruction/verification/comparator/Definitions.lean#L483-L489) under its growth assumptions. Here the proof separates it from the existence and growth argument. Only one open patch per order has to agree. A finite number of point values would not justify this proof.

**Integrability.** When a Wightman record is present, [BoundaryOf.recognized](OSBoundary.lean#L190) identifies any Wick witness with the canonical difference kernel on its forward tube. Only compact tests along one ray are needed for recognition. [regular_slices](OSBoundary.lean#L203) proves the corresponding tensor estimate directly from holomorphy and a single compact-height growth bound at each height. [BoundaryOf.integrable](OSBoundary.lean#L210) gives integrability on every forward real slice against every Schwartz test.

The unrestricted Euclidean integral calls for a different argument. At an order where the Schwinger functional $S_n$ is linear and nonzero, choose $g$ with $S_n(g)\ne0$. If $S_n(f)=0$, then $g$ and $f+g$ both have nonzero integrals. Both integrands must therefore be integrable. Subtract them. For $S_n(f)\ne0$ no subtraction is needed. At an order where $S_n$ is identically zero, the local argument identifies both the tube kernel and the boundary with zero. Choose the zero representative everywhere at this order. This need not preserve values of an arbitrary witness outside the tube.

[IntegrablePair](OSBoundary.lean#L249) records these two integrability requirements. [integrable_pair_iff](OSBoundary.lean#L258) proves the resulting equivalence for a linear Schwinger family and a Wightman record. [osii_reduction](OSBoundary.lean#L277) retains the OS II growth condition. The general forward and OS II propositions have different hypotheses.

## Reproduce the comparison

First run the [main verifier](../verification/README.md) in a clean checkout. Then run from the repository root

```sh
python3 -B comparison/check.py --fetch --resume --match
```

The [driver](check.py) hashes 39 unmodified files using [sources.tsv](sources.tsv), compiles them with the library's stable Lean 4.35.0 and Mathlib, and checks the three modules above. Each manifest line gives a module name, a pinned URL and its SHA-256 digest. The sources are 16 files from [OSReconstruction](https://github.com/xiyin137/OSreconstruction/tree/cf0904e34a7c146a9f312f601e3707dca4a87697) and 23 from [gaussian-field](https://github.com/mrdouglasny/gaussian-field/tree/e28a381288f0c6cdd275f9fd84cfb1b20feea957). The selected OSReconstruction revision specifies Lean 4.35.0-rc4. This checks the selected files on the release toolchain. It does not build the complete upstream projects.

* `--fetch` downloads only missing sources. `--fetch --fetch-only` prepares and checks them without invoking Lean. The default source directory is `.lake/comparison/sources`.
* `--sources DIR` reads an offline copy laid out by module name, with dots replaced by subdirectories and suffix `.lean`. All 39 hashes must still match.
* `--resume` reuses matching local objects from the library and comparison. For a fresh compilation of both, omit the flag. Use `--lean-env DIR` if the main verification used a prepared installation.
* `--match` compares the result with [checks.txt](checks.txt). The reports and logs for the current run are in `.lake/comparison`. The comparison digest covers the manifest, the three modules, [Replay.lean](Replay.lean) and [check.py](check.py). The main input digest binds the library and its verifier separately.

The recorded run has 132 warnings in the unmodified upstream sources. The comparison modules have none. There are 45 named axiom reports. The [kernel replay](Replay.lean) checks 90 safe comparison declarations, including 78 theorem declarations, together with 347 additional declarations from the external sources. The axiom closure contains `propext`, `Classical.choice` and `Quot.sound`.

The two distribution record equivalences, local uniqueness and integrability checks are unconditional under their stated data hypotheses. In the three composition theorems the corresponding upstream reconstruction proposition is an explicit premise. The comparison neither imports those full proofs nor proves tensor Osterwalder–Schrader reconstruction.
