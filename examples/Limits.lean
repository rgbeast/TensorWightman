module

public import TensorWightman

@[expose] public section

/-!
# Admissibility and limits from scalar data

The sequence can be presented without identifying its Hilbert spaces.
All scalars, including the limiting distributions, are complex-valued.
-/

set_option autoImplicit false
noncomputable section
open TensorWightman TensorWightman.QFT Filter Topology
open ComponentData JointVacuum EuclideanStates
open Fields (Index)
open scoped Real

namespace LimitClient
variable {Tag : Type} {r : Tag → ℕ} {D : Kernels r} {A : ℕ → Kernels r}

example [Countable Tag] : Countable (Testing.Query r) := Testing.countable_queries r

example : (∀ q, Testing.check D q) ↔ ∃ X : OperatorTheory.System r, X.Matches D :=
  Testing.operator_iff D

example (h : ProductLimits A) : ∃! D : Kernels r, WeakLimit A atTop D :=
  product_limits_iff.mp h

example {b : ℝ} (hb : 0 < b) (w : WeakLimit A atTop D)
    (hg : ∀ k, MassBound (A k) b) {M : Model (TensorLabels.Space r)} (m : Represents D M) :
    M.data.J.projection {p | p ≠ 0 ∧ Last.square p < b^2} = 0 :=
  (w.mass_bound hb (Eventually.of_forall hg)).in_model hb m

/- A degree-two Gram sequence controls order four for arbitrary species.
No gap hypothesis is present in the next two examples. -/
example (hd : DiagonalBounds A) (ha : ∀ k, WightmanAxioms (A k))
    (w : WightmanAxioms D) (V : Windows (Index r)) :
    GramConvergence ha w V 2 ↔ WeakThrough A D 4 :=
  gram_convergence_iff_of_bounds hd ha w V 2

example (hd : DiagonalBounds A) (ha : ∀ k, WightmanAxioms (A k))
    (V : Windows (Index r))
    (he : ∀ s t : Sample V, s.1 ≤ 2 → t.1 ≤ 2 →
      ∃ z, Tendsto (fun k => ((ha k).sampled V).gram s t) atTop (𝓝 z)) :
    ∃ D : Kernels r, Kinematics D ∧ WeakThrough A D 4 ∧
      ∀ B : Kernels r, WeakThrough A B 4 → SameThrough D B 4 :=
  gram_completion_of_bounds hd ha V 2 he

example {I : Type} {X : I → Kernels r} {L : Filter I} (hb : ProductBounds X)
    (hk : ∀ᶠ i in L, Kinematics (X i)) (hD : Kinematics D) (V : Windows (Index r)) :
    EntryLimit X L D V (Balanced 4) ↔ WeakLimitThrough X L D 4 :=
  balanced_limit_iff hb hk hD V 4

example (ha : ∀ k, WightmanAxioms (A k)) (w : WightmanAxioms D)
    (V : Windows (Index r)) :
    WeakThrough A D 4 ↔ DiagonalThrough A 2 ∧ GramConvergence ha w V 2 :=
  weak_through_iff ha w V 2

example (h : ProductBounds A) (hk : ∀ i, Kinematics (A i)) (V : Windows (Index r)) :
    LocalLimits A ↔ WindowLimits A V := local_iff_windows h hk V

variable {b : ℝ} (hb : 0 < b) (hg : ∀ k, MassBound (A k) b)
    (h : DiagonalBounds A)

include hb hg h in
example [Countable Tag] : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ D : Kernels r,
    WeakLimit (fun k => A (φ k)) atTop D ∧ WightmanAxioms D ∧ MassBound D b :=
  gapped_subsequence hb hg h

include hb hg h in
example (hl : LocalLimits A) : ∃! D : Kernels r,
    WeakLimit A atTop D ∧ WightmanAxioms D ∧ MassBound D b :=
  gapped_local hb hg h hl

include hb hg h in
example (V : Windows (Index r)) (hs : ∀ s : Sample V, ∃ z,
    Tendsto (fun k => ((hg k).axioms.sampled V).gram (emptySample V) s) atTop (𝓝 z)) :
    ∃! D : Kernels r, WeakLimit A atTop D ∧ WightmanAxioms D ∧ MassBound D b :=
  gapped_windows hb hg h V hs

example (ha : ∀ k, WightmanAxioms (A k)) (hd : DiagonalBounds A)
    (w : WightmanAxioms D) (V : Windows (Index r)) :
    (∀ s t : Sample V, Tendsto (fun k => ((ha k).sampled V).gram s t)
      atTop (𝓝 ((w.sampled V).gram s t))) ↔ WeakLimit A atTop D :=
  full_gram_convergence_iff hd ha w V

-- The earlier subsequence argument remains available.
example [Countable Tag] (hd : DiagonalBounds A) (hb : 0 < b) (hg : ∀ k, MassBound (A k) b)
    (w : WightmanAxioms D) (V : Windows (Index r)) (d : ℕ) :
    GramConvergence (fun k => (hg k).axioms) w V d ↔ WeakThrough A D (2*d) :=
  gram_convergence_iff hd hb hg w V d

end LimitClient
