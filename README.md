# TensorWightman

**Mixed bosonic tensor fields in 3+1 dimensions, formalized in Lean 4.35.0**

[Paper (PDF)](paper.pdf) · [Article sources](paper) · [Mathematical guide](GUIDE.md) · [Examples](examples) · [Proof checks](verification) · [Scalar comparison](comparison) · [Licenses](LICENSE)

Grigory I. Rubtsov, Institute for Nuclear Research of the Russian Academy of Sciences · [ORCID](https://orcid.org/0000-0002-6106-2673)

## What determines a tensor field theory?

Start with scalar tempered distributions for every ordered word of field components, including mixed words. Each species has an arbitrary finite tensor rank. Components obey the Hermitian adjoint rule. A scalar, a current and a rank-two tensor can all occur in the [same hierarchy](examples/Multiplet.lean).

* **Reconstruction.** Six [distributional conditions](TensorWightman/WightmanAxioms.lean) are equivalent to a [common-domain operator realization](TensorWightman/OperatorDistributions.lean). The construction recovers the full joint distributions, Hilbert space, vacuum, fields, Poincaré action and joint spectral measure. Unitary uniqueness holds on the cyclic polynomial cores.
* **Determination.** One reflected split at each order, sampled at rational points of open ordered windows, determines the distributions under translation and spectrum conditions. One event in a nonempty left block may stay fixed. In another test, each insertion is an independent local translate of a single compactly supported profile.
* **Approximation and existence.** Uniform diagonal bounds give finite estimates for smeared observables. A separate feasibility theorem characterizes the existence of a Wightman hierarchy realizing prescribed readings. Its bounds and clustering schedule must be fixed across finite trials. These are nonconstructive results.

The [paper](paper.pdf) gives precise hypotheses, proofs, related work and links to the Lean declarations at [v1.0.0](https://github.com/rgbeast/TensorWightman/tree/v1.0.0). The main library depends directly only on Mathlib. A separate [checked conversion](comparison) relates the one-species rank-zero case to the scalar Wightman records of OSReconstruction in three spatial dimensions.

## Build and use

Install Lean and Lake with [elan](https://github.com/leanprover/elan). The [toolchain](lean-toolchain) and [manifest](lake-manifest.json) fix the versions. In a clean checkout, fetch the dependency objects and build the library.

```sh
git clone https://github.com/rgbeast/TensorWightman.git
cd TensorWightman
git switch --detach v1.0.0
lake exe cache get
lake build TensorWightman
lake env lean examples/Standard.lean
```

For a client with the same toolchain, add this dependency to `lakefile.toml` and run `lake update tensorWightman`.

```toml
[[require]]
name = "tensorWightman"
git = "https://github.com/rgbeast/TensorWightman.git"
rev = "v1.0.0"
```

Two statements from the [standard example](examples/Standard.lean) illustrate the interface. The `module` header lets the client use Lean’s public module interfaces. Keep it at the top of the file.

```lean
module

public import TensorWightman

@[expose] public section

open TensorWightman TensorWightman.QFT
open Reconstruction ComponentData JointVacuum OperatorTheory
open Fields (Index)
open TensorLabels (component)

variable {Tag : Type} {r : Tag → ℕ} {D : Kernels r}

example : WightmanAxioms D ↔ ∃ X : System r, X.Matches D :=
  OperatorTheory.realization_iff D

example (h : WightmanAxioms D) {n : ℕ} (i : Fin n → Index r) (F : JointTest n) :
    h.reconstruct.distribution (component ∘ i) F = D i F :=
  DFunLike.congr_fun (h.joint_recovery i) F
```

## Where to start

| Question | Guide | Lean example |
| --- | --- | --- |
| How do the axioms give fields and products smeared with joint tests? | [Conventions and reconstruction](GUIDE.md) | [Packets](examples/Packets.lean) |
| Which growth hypotheses give tempered spectral boundaries? | [Analytic reconstruction](TUBES.md) | [Analytic](examples/Analytic.lean) |
| What can one recover about the Hamiltonian and the gap? | [Energy and mass](GUIDE.md) | [Euclidean](examples/Euclidean.lean) |
| What can a finite number of noisy readings determine? | [Orders and estimates](FINITE.md) | [Finite](examples/Finite.lean) |
| Which spectral sets can local smearing detect? | [Local probes and mixed words](LOCAL.md) | [LocalData](examples/LocalData.lean) |
| What if the approximating Hilbert spaces or truncation orders change? | [Convergence](LIMITS.md) | [Limits](examples/Limits.lean) |
| Can prescribed observations come from a Wightman theory? | [Finite feasibility](EXISTENCE.md) | [Existence](examples/Existence.lean) |
| How do scalar coordinates, reduction and Fourier signs agree? | [Scalar conventions](SCALAR.md) | [Scalar](examples/Scalar.lean) |

## Reproduce the proof checks

With the dependencies prepared, Git and Python 3.10 or newer, run the [library verifier](verification/README.md). It compiles its own objects, replays 9,032 safe declarations in the Lean kernel and checks ten examples. The second command is optional. It downloads 39 pinned files to check the [OSReconstruction comparison](comparison/README.md).

```sh
python3 -B verification/verify.py --match
python3 -B comparison/check.py --fetch --resume --match
```

The [library report](verification/checks.txt) and [comparison report](comparison/checks.txt) record the source digests and axiom checks. Both transitive closures contain only `propext`, `Classical.choice` and `Quot.sound`. The [paper build](paper/README.md) is independent of Lean compilation.

## Scope and attribution

The project grew out of [Physics Commons (OpenRSI-Physics), problem PC-141](https://openrsi.foundation/openrsi-physics/#commons/p/PC-141), in the [Physics Commons catalogue](https://doi.org/10.5281/zenodo.25305117). It assumes no gauge group, distinguished stress tensor or positive mass gap. The gap criteria test a proposed bound. The derivation of the analytic input from Euclidean axioms lies outside v1.0.0. Establishing the required data for Yang–Mills theory remains open.

See [source history and assistance](PROVENANCE.md), the [work log](log.md) and [citation metadata](CITATION.cff).

## Applications and subsequent developments

[TensorOS](https://github.com/rgbeast/TensorOS) formalizes
Osterwalder–Schrader reconstruction for tensor fields in four spacetime
dimensions. Starting from Euclidean Schwinger functions, it uses our
tube analysis to [reconstruct mixed distributions satisfying the tensor Wightman axioms](https://github.com/rgbeast/TensorOS/blob/9deb01715bc4796bc625d5c5cabecd0236df51f2/TensorOS/OriginalGrowth.lean#L107)
and our operator reconstruction to [identify the reflected and physical Hilbert spaces](https://github.com/rgbeast/TensorOS/blob/9deb01715bc4796bc625d5c5cabecd0236df51f2/TensorOS/OSUnitary.lean#L43).
The [TensorOS preprint](https://github.com/rgbeast/TensorOS/blob/9deb01715bc4796bc625d5c5cabecd0236df51f2/paper.pdf) also gives an
exact criterion for the factorial growth hypothesis. See the
[core verification report](https://github.com/rgbeast/TensorOS/blob/9deb01715bc4796bc625d5c5cabecd0236df51f2/verification/core-checks.txt).

A second application, [pc141-tensor](https://github.com/rgbeast/pc141-tensor),
[proves a sharp mass-gap implication](https://github.com/rgbeast/pc141-tensor/blob/0f2fcd39f77b20be953110fc6179cd248b6613f0/PC141Tensor.lean#L40)
for a symmetric conserved stress tensor with the normalized local
charge law and a positive spin-two threshold. It builds on the
[earlier spectral argument](https://github.com/rgbeast/ym-spin-two).

## Licenses

The [license notice](LICENSE) covers this repository and the original files in [v1.0.0](https://github.com/rgbeast/TensorWightman/releases/tag/v1.0.0).

* [Apache-2.0](LICENSES/Apache-2.0.txt) covers the Lean library, examples, scripts, configuration and code snippets.
* [CC BY 4.0](LICENSES/CC-BY-4.0.txt) covers the paper, including the [release PDF](https://github.com/rgbeast/TensorWightman/releases/download/v1.0.0/paper.pdf), documentation and data.

External dependencies and cited works retain their own licenses.
