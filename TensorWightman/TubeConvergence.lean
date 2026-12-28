module

public import TensorWightman.ForwardLimits
public import TensorWightman.ForwardSamples

@[expose] public section

/-!
# Finite-order convergence on the difference tubes

One can pass between reflection samples, interior germs, compact
convergence on the full tubes, and joint boundary distributions.
No limit at an order above the cutoff is assumed.
-/

noncomputable section
open Set Function Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.ComponentData
open Profile Tube JointVacuum EuclideanStates
open Forward (ComplexPoints afterFirst domain)
open Fields (Index)

variable {I : Type} {Tag : Type} {r : Tag → ℕ} {A : I → Kernels r} {D : Kernels r}
    {L : Filter I} {d n : ℕ} {R : ℕ → ℕ → Prop} {V : Windows (Index r)}

def tubeValue (D : Kernels r) (i : Fin n → Index r) : ComplexPoints n → ℂ :=
  Forward.kernel (afterFirst n) (D i)

/-- Local uniform convergence on the full difference tubes. -/
def TubeLimitThrough (A : I → Kernels r) (L : Filter I) (D : Kernels r) (d : ℕ) : Prop :=
  ∀ {n : ℕ}, n ≤ d → ∀ i : Fin n → Index r,
    TendstoLocallyUniformlyOn (fun k => tubeValue (A k) i) (tubeValue D i) L
      (domain (afterFirst n))

/-- Pointwise convergence in one open neighborhood per component. -/
def TubeGermsThrough (A : I → Kernels r) (L : Filter I) (D : Kernels r) (d : ℕ) : Prop :=
  ∀ {n : ℕ}, n ≤ d → ∀ i : Fin n → Index r, ∃ z ∈ domain (afterFirst n),
    ∀ᶠ w in 𝓝 z, Tendsto (fun k => tubeValue (A k) i w) L (𝓝 (tubeValue D i w))

/-- The constants may depend on the labels and the order, but are
independent of the index, real part and distance to the boundary. -/
def TubeBoundsThrough (A : I → Kernels r) (d : ℕ) : Prop :=
  ∀ {n : ℕ}, n ≤ d → ∀ i : Fin n → Index r, ∃ C : ℝ, ∃ N : ℕ, 0 < C ∧
    ∀ k, Forward.Estimate (afterFirst n) (A k i) C N

theorem ProductBoundsThrough.tubes (hb : ProductBoundsThrough A d)
    (ha : ∀ k, Kinematics (A k)) : TubeBoundsThrough A d := by
  intro n hn i
  exact Forward.family_growth (fun k => Forward.conserved_support ((ha k).spectrum i))
    (product_bound _ (hb hn i))

theorem WeakLimitThrough.tubes (hw : WeakLimitThrough A L D d) (hb : ProductBoundsThrough A d) :
    TubeLimitThrough A L D d := by
  intro n hn i
  exact Forward.locally_uniform _ (hb hn i) (hw hn i)

theorem TubeLimitThrough.compact (h : TubeLimitThrough A L D d)
    (hn : n ≤ d) (i : Fin n → Index r) {K : Set (ComplexPoints n)}
    (hk : IsCompact K) (he : K ⊆ domain (afterFirst n)) :
    TendstoUniformlyOn (fun k => tubeValue (A k) i) (tubeValue D i) L K :=
  (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hk).mp ((h hn i).mono he)

theorem TubeLimitThrough.germs (h : TubeLimitThrough A L D d) : TubeGermsThrough A L D d := by
  intro n hn i
  obtain ⟨y,hy⟩ := Forward.directions_nonempty (afterFirst n)
  have hz := Forward.point_mem 0 hy
  exact ⟨_,hz,((Forward.domain_open _).eventually_mem hz).mono fun _ he =>
    (h hn i).tendsto_at he⟩

theorem TubeGermsThrough.weak (h : TubeGermsThrough A L D d)
    (hb : ProductBoundsThrough A d) (ha : ∀ᶠ i in L, Kinematics (A i))
    (k : Kinematics D) : WeakLimitThrough A L D d := by
  intro n hn i
  obtain ⟨z,hz,e⟩ := h hn i
  exact Forward.weak_of_germ (hb hn i)
    (ha.mono fun _ hk => Forward.conserved_support (hk.spectrum i))
    (Forward.conserved_support (k.spectrum i)) hz e

theorem finite_tube_iff (hb : ProductBoundsThrough A d)
    (ha : ∀ᶠ i in L, Kinematics (A i)) (k : Kinematics D) :
    TubeLimitThrough A L D d ↔ WeakLimitThrough A L D d :=
  ⟨fun h => TubeGermsThrough.weak (TubeLimitThrough.germs h) hb ha k,fun w => w.tubes hb⟩

theorem finite_germs_iff (hb : ProductBoundsThrough A d)
    (ha : ∀ᶠ i in L, Kinematics (A i)) (k : Kinematics D) :
    TubeGermsThrough A L D d ↔ TubeLimitThrough A L D d :=
  ⟨fun h => WeakLimitThrough.tubes (h.weak hb ha k) hb,TubeLimitThrough.germs⟩

theorem entry_tube_iff (hb : ProductBoundsThrough A d)
    (ha : ∀ᶠ i in L, Kinematics (A i)) (k : Kinematics D)
    (V : Windows (Index r)) (hc : CoversOrders R d) (hr : ∀ n m, R n m → n + m ≤ d) :
    EntryLimit A L D V R ↔ TubeLimitThrough A L D d :=
  (finite_entry_iff hb ha k V hc hr).trans (finite_tube_iff hb ha k).symm

theorem EntryLimits.tube_completion [L.NeBot] (h : EntryLimits A L V R)
    (hc : CoversOrders R d) (hb : ProductBounds A) (ha : ∀ᶠ i in L, Kinematics (A i)) :
    ∃ (u : Ultrafilter I) (D : Kernels r), ↑u ≤ L ∧ WeakLimit A u D ∧
      Kinematics D ∧ WeakLimitThrough A L D d ∧ TubeLimitThrough A L D d := by
  obtain ⟨u,D,hu,w,k,e⟩ := h.completion hc hb ha
  exact ⟨u,D,hu,w,k,e,e.tubes (hb.through _)⟩

variable {S : ℕ → Kernels r}

theorem WeakThrough.tubes (w : WeakThrough S D d) : TubeLimitThrough S atTop D d :=
  WeakLimitThrough.tubes w w.bounds

theorem weak_tube_iff (ha : ∀ k, Kinematics (S k)) (k : Kinematics D) (d : ℕ) :
    WeakThrough S D (2*d) ↔ DiagonalThrough S d ∧ TubeLimitThrough S atTop D (2*d) :=
  ⟨fun w => ⟨ProductBoundsThrough.diagonal w.bounds,w.tubes⟩,
    fun h => TubeGermsThrough.weak (TubeLimitThrough.germs h.2) (h.1.products ha) (Eventually.of_forall ha) k⟩

theorem gram_tube_iff (hd : DiagonalThrough S d) (ha : ∀ k, WightmanAxioms (S k))
    (h : WightmanAxioms D) (V : Windows (Index r)) :
    GramConvergence ha h V d ↔ TubeLimitThrough S atTop D (2*d) := by
  have hk := fun k => (ha k).kinematics
  exact (finite_gram_iff hd ha h V).trans
    (finite_tube_iff (hd.products hk) (Eventually.of_forall hk) h.kinematics).symm

end TensorWightman.QFT.ComponentData
