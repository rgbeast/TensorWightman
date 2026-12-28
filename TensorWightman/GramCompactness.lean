module

public import TensorWightman.ReflectedLimits

@[expose] public section

/-!
# Convergence of sampled Gram matrices without a common mass gap

The sampled Gram matrix comes from a realization at each index. The
identification of weak limits is purely distributional. It does not
use clustering of an auxiliary limit or a countable species type.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.ComponentData
open Profile Tube JointVacuum EuclideanStates
open Fields (Index)

variable {Tag : Type} {r : Tag → ℕ} {A : ℕ → Kernels r} {B D : Kernels r}
    {V : Windows (Index r)} {d : ℕ} {ha : ∀ k, WightmanAxioms (A k)} {h : WightmanAxioms B}

lemma reflectionEntries (ha : ∀ k, WightmanAxioms (A k)) (s t : Sample V) :
    (fun k => reflectionEntry (A k) s t) = fun k => ((ha k).sampled V).gram s t :=
  funext fun k => (ha k).reflectionEntry_eq s t

theorem GramConvergence.entries (hg : GramConvergence ha h V d) :
    EntryLimit A atTop B V (Rectangle d d) := by
  intro s t hst
  rw [reflectionEntries ha s t,h.reflectionEntry_eq]
  exact hg s t hst.1 hst.2

theorem GramConvergence.identify (hg : GramConvergence ha h V d)
    {L : Filter ℕ} [L.NeBot] (hl : L ≤ atTop) (w : WeakLimit A L D) :
    SameThrough D B (2*d) := by
  rw [two_mul]
  exact hg.entries.identify (rectangle_covers d d)
    (Eventually.of_forall fun k => (ha k).kinematics) h.kinematics hl w

theorem GramConvergence.weak (hg : GramConvergence ha h V d) (hb : ProductBounds A) :
    WeakThrough A B (2*d) := by
  rw [two_mul]
  exact hg.entries.weak (rectangle_covers d d) hb
    (Eventually.of_forall fun k => (ha k).kinematics) h.kinematics

/-- A specified Wightman target. Neither a common gap nor countable species
are needed to pass from degrees at most d to all tests through order 2d. -/
theorem gram_convergence_iff_of_bounds (hd : DiagonalBounds A)
    (ha : ∀ k, WightmanAxioms (A k)) (h : WightmanAxioms B)
    (V : Windows (Index r)) (d : ℕ) :
    GramConvergence ha h V d ↔ WeakThrough A B (2*d) :=
  ⟨fun hg => hg.weak (hd.products ha),fun w => w.gram ha h V⟩

/-- One pair of degrees for each order suffices, including odd top orders. -/
theorem balanced_gram_iff (hd : DiagonalBounds A)
    (ha : ∀ k, WightmanAxioms (A k)) (h : WightmanAxioms B)
    (V : Windows (Index r)) (d : ℕ) :
    (∀ s t : Sample V, Balanced d s.1 t.1 →
      Tendsto (fun k => ((ha k).sampled V).gram s t) atTop (𝓝 ((h.sampled V).gram s t))) ↔
    WeakThrough A B d := by
  rw [WeakThrough,← balanced_limit_iff (hd.products ha)
    (Eventually.of_forall fun k => (ha k).kinematics) h.kinematics V]
  unfold EntryLimit
  simp_rw [reflectionEntries ha,h.reflectionEntry_eq]

theorem entry_limits_of_gram (ha : ∀ k, WightmanAxioms (A k)) (V : Windows (Index r)) (d : ℕ)
    (he : ∀ s t : Sample V, s.1 ≤ d → t.1 ≤ d →
      ∃ z, Tendsto (fun k => ((ha k).sampled V).gram s t) atTop (𝓝 z)) :
    EntryLimits A atTop V (Rectangle d d) := by
  intro s t hst
  rw [reflectionEntries ha]
  exact he s t hst.1 hst.2

/-- Existence of weak limits for the specified orders, with a full
kinematic extension. Additional input is needed for a Wightman extension. -/
theorem gram_completion_of_bounds (hd : DiagonalBounds A)
    (ha : ∀ k, WightmanAxioms (A k)) (V : Windows (Index r)) (d : ℕ)
    (he : ∀ s t : Sample V, s.1 ≤ d → t.1 ≤ d →
      ∃ z, Tendsto (fun k => ((ha k).sampled V).gram s t) atTop (𝓝 z)) :
    ∃ D : Kernels r, Kinematics D ∧ WeakThrough A D (2*d) ∧
      ∀ B : Kernels r, WeakThrough A B (2*d) → SameThrough D B (2*d) := by
  have hl := entry_limits_of_gram ha V d he
  obtain ⟨_,D,_,_,k,w⟩ := hl.completion (rectangle_covers d d) (hd.products ha)
    (Eventually.of_forall fun j => (ha j).kinematics)
  rw [two_mul]
  exact ⟨D,k,w,fun _ u => w.unique u⟩

/-- A candidate need only arise as a weak limit along one finer filter.
This transfers convergence to the original sequence at the specified orders. -/
theorem gram_through_of_cluster (hd : DiagonalBounds A)
    (ha : ∀ k, WightmanAxioms (A k)) (V : Windows (Index r)) (d : ℕ)
    (he : ∀ s t : Sample V, s.1 ≤ d → t.1 ≤ d →
      ∃ z, Tendsto (fun k => ((ha k).sampled V).gram s t) atTop (𝓝 z))
    {L : Filter ℕ} [L.NeBot] (hl : L ≤ atTop) (w : WeakLimit A L D) :
    WeakThrough A D (2*d) := by
  have he' := entry_limits_of_gram ha V d he
  have hk := Eventually.of_forall (f := (atTop : Filter ℕ)) fun j => (ha j).kinematics
  rw [WeakThrough,two_mul]
  exact (he'.realized hl w).weak (rectangle_covers d d)
    (hd.products ha) hk (w.kinematics (hk.filter_mono hl))

end TensorWightman.QFT.ComponentData
