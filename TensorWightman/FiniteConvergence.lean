module

public import TensorWightman.FiniteBounds
public import TensorWightman.GramCompactness

@[expose] public section

/-!
# Convergence with bounds only at the observed orders

Identification can be applied one tuple at a time. This removes every
bound above the last order being tested. In the sequential case the
remaining bounds are necessary for weak convergence.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT
open Profile Tube Multi JointVacuum EuclideanStates
open ComponentData (RationalPoints embed laplaceTest)
open Lists (Cut)
open Fields (Index)
open Corr (SpaceTest)
open Schwartz (BoundedAt)

variable {I : Type} {L : Filter I} {n m l : ℕ}

namespace JointVacuum
variable {T : I → Functional l} {D : Functional l}

theorem ShiftInvariant.of_limit [L.NeBot]
    (ha : ∀ᶠ k in L, ShiftInvariant (T k))
    (hw : ∀ F, Tendsto (fun k => T k F) L (𝓝 (D F))) : ShiftInvariant D := by
  intro a F
  exact tendsto_nhds_unique (hw _) ((hw F).congr' (ha.mono fun _ h => (h a F).symm))

theorem TailSupport.of_limit [L.NeBot]
    (ha : ∀ᶠ k in L, TailSupport (T k))
    (hw : ∀ F, Tendsto (fun k => T k F) L (𝓝 (D F))) : TailSupport D := by
  intro F hf hs
  exact tendsto_nhds_unique (hw (toPosition l F)) (tendsto_const_nhds.congr'
    (ha.mono fun _ h => (h F hf hs).symm))

/-- The scalar step has no positivity or covariance requirement beyond
a common translation. No information at any other arity enters. -/
theorem reflected_limit (C : Cut n m l) (V : Window n) (W : Window m)
    (hb : ∀ f : Fin l → SpaceTest, BoundedAt T (product f))
    (ha : ∀ᶠ k in L, ShiftInvariant (T k) ∧ TailSupport (T k))
    (hi : ShiftInvariant D) (ht : TailSupport D)
    (he : ∀ q : RationalPoints n, embed q ∈ V.region →
      ∀ p : RationalPoints m, embed p ∈ W.region →
      let F := laplaceTest (C.fuse (delta n (embed q)) (delta m (embed p)))
      Tendsto (fun k => T k F) L (𝓝 (D F))) :
    ∀ F, Tendsto (fun k => T k F) L (𝓝 (D F)) := by
  intro F
  apply (tendsto_iff_ultrafilter _ _ _).mpr
  intro u hu
  obtain ⟨B,w⟩ := ultralimit u T hb
  have h := ha.filter_mono hu
  have ib := ShiftInvariant.of_limit (h.mono fun _ e => e.1) w
  have tb := TailSupport.of_limit (h.mono fun _ e => e.2) w
  have eq : B = D := by
    apply reflected_injective C V W ib hi tb ht
    intro q hq p hp
    exact tendsto_nhds_unique (w _) ((he q hq p hp).mono_left hu)
  rw [← eq]
  exact w F

end JointVacuum

namespace ComponentData
variable {Tag : Type} {r : Tag → ℕ} {A : I → Kernels r} {D : Kernels r}
    {d : ℕ} {R : ℕ → ℕ → Prop} {V : Windows (Index r)}

theorem EntryLimit.weak_through (h : EntryLimit A L D V R) (hc : CoversOrders R d)
    (hb : ProductBoundsThrough A d) (ha : ∀ᶠ i in L, Kinematics (A i))
    (k : Kinematics D) : WeakLimitThrough A L D d := by
  intro l hl
  obtain ⟨n,m,rfl,hr⟩ := hc l hl
  intro a
  let C := Cut.atLength n m
  obtain ⟨i,j,rfl⟩ := C.join_onto a
  apply reflected_limit C (V i) (V j) (hb hl _) (ha.mono fun _ hk =>
    ⟨hk.invariant _,tails_of_conserved (hk.spectrum _)⟩)
    (k.invariant _) (tails_of_conserved (k.spectrum _))
  intro q hq p hp
  have he := h ⟨n,i,q,hq⟩ ⟨m,j,p,hp⟩ hr
  simp_rw [reflectionEntry_eq] at he
  exact (tendsto_const_smul_iff₀ (reflectionPhase_ne i j)).mp he

theorem finite_entry_iff (hb : ProductBoundsThrough A d)
    (ha : ∀ᶠ i in L, Kinematics (A i)) (k : Kinematics D)
    (V : Windows (Index r)) (hc : CoversOrders R d) (hr : ∀ n m, R n m → n + m ≤ d) :
    EntryLimit A L D V R ↔ WeakLimitThrough A L D d :=
  ⟨fun e => e.weak_through hc hb ha k,fun w => w.entries V hr⟩

variable {S : ℕ → Kernels r}

theorem WeakThrough.bounds (w : WeakThrough S D d) : ProductBoundsThrough S d := by
  intro n hn i f
  obtain ⟨C,hC⟩ := (w hn i (product f)).norm.bddAbove_range
  exact ⟨C,fun k => hC ⟨k,rfl⟩⟩

theorem finite_gram_iff (hd : DiagonalThrough S d)
    (ha : ∀ k, WightmanAxioms (S k)) (h : WightmanAxioms D) (V : Windows (Index r)) :
    GramConvergence ha h V d ↔ WeakThrough S D (2*d) := by
  refine ⟨fun g => ?_,fun w => w.gram ha h V⟩
  have hk := fun i => (ha i).kinematics
  have hc : CoversOrders (Rectangle d d) (2*d) := by
    rw [two_mul]
    exact rectangle_covers d d
  intro n hn i F
  exact g.entries.weak_through hc (hd.products hk) (Eventually.of_forall hk) h.kinematics hn i F

/-- All boundedness tests in this equivalence use orders at most twice
the observed degree. No compactness above that order is postulated. -/
theorem weak_through_iff (ha : ∀ k, WightmanAxioms (S k)) (h : WightmanAxioms D)
    (V : Windows (Index r)) (d : ℕ) :
    WeakThrough S D (2*d) ↔ DiagonalThrough S d ∧ GramConvergence ha h V d :=
  ⟨fun w => ⟨ProductBoundsThrough.diagonal w.bounds,w.gram ha h V⟩,
    fun g => (finite_gram_iff g.1 ha h V).mp g.2⟩

end ComponentData
end TensorWightman.QFT
