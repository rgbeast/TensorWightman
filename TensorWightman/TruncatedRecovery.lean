module

public import TensorWightman.TruncatedLimits

@[expose] public section

/-!
# Recovery of finite hierarchies without a prescribed limit

The selected pairs can consist of one cut per order. A common
ultrafilter gives tempered functionals only through that order.
Analytic uniqueness at each cut removes the choice of ultrafilter.
-/

noncomputable section
open Set Function Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.ComponentData
open Profile Tube Multi JointVacuum Reconstruction EuclideanStates
open Fields (Index)
open Lists (Cut)

variable {I : Type} {Tag : Type} {r : Tag → ℕ} {A : I → Kernels r} {D B : Kernels r}
    {d : ℕ} {L : Filter I} {V : Windows (Index r)} {R : ℕ → ℕ → Prop}

theorem EntryLimit.spectral (h : EntryLimit A L D V R) (hc : CoversOrders R d)
    (hb : ProductBoundsThrough A d) (ha : ∀ᶠ i in L, SpectralThrough (A i) d)
    (k : SpectralThrough D d) : WeakLimitThrough A L D d := by
  intro l hl
  obtain ⟨n,m,rfl,hr⟩ := hc l hl
  intro a
  let C := Cut.atLength n m
  obtain ⟨i,j,rfl⟩ := C.join_onto a
  apply reflected_limit C (V i) (V j) (hb hl _) (ha.mono fun _ hk =>
    ⟨hk.invariant hl _,(hk.spectrum hl _).tails⟩) (k.invariant hl _) (k.spectrum hl _).tails
  intro q hq p hp
  have he := h ⟨n,i,q,hq⟩ ⟨m,j,p,hp⟩ hr
  simp_rw [reflectionEntry_eq] at he
  exact (tendsto_const_smul_iff₀ (reflectionPhase_ne i j)).mp he

theorem spectral_entry_iff (hb : ProductBoundsThrough A d)
    (ha : ∀ᶠ i in L, SpectralThrough (A i) d) (h : SpectralThrough D d)
    (V : Windows (Index r)) (hc : CoversOrders R d) (hr : ∀ n m, R n m → n+m ≤ d) :
    EntryLimit A L D V R ↔ WeakLimitThrough A L D d :=
  ⟨fun e => e.spectral hc hb ha h,fun w => w.entries V hr⟩

theorem EntryLimits.recover [L.NeBot] (h : EntryLimits A L V R) (hc : CoversOrders R d)
    (hb : ProductBoundsThrough A d) (ha : ∀ᶠ i in L, SpectralThrough (A i) d) :
    ∃! D : Kernels r, ZeroAbove D d ∧ SpectralThrough D d ∧ WeakLimitThrough A L D d := by
  obtain ⟨u,hu⟩ := Ultrafilter.exists_le L
  obtain ⟨D,hz,w⟩ := hb.ultralimit u
  have k := w.spectral (ha.filter_mono hu)
  let Q (n m : ℕ) := R n m ∧ n+m ≤ d
  have hq : CoversOrders Q d := by
    intro l hl
    obtain ⟨n,m,rfl,hm⟩ := hc l hl
    exact ⟨n,m,rfl,hm,hl⟩
  have he : EntryLimit A L D V Q := by
    intro s t hst
    obtain ⟨z,hz⟩ := h s t hst.1
    have ht := w.entries (R := Q) V (fun _ _ h => h.2) s t hst
    rw [← tendsto_nhds_unique (hz.mono_left hu) ht]
    exact hz
  have hw : WeakLimitThrough A L D d := he.spectral hq hb ha k
  exact ⟨D,⟨hz,k,hw⟩,fun _ e => ZeroAbove.unique e.1 hz (WeakLimitThrough.unique e.2.2 hw)⟩

theorem EntryLimits.truncated [L.NeBot] (h : EntryLimits A L V R) (hc : CoversOrders R d)
    (hb : ProductBoundsThrough A d) (ha : ∀ᶠ i in L, Truncated (A i) d) :
    ∃! D : Kernels r, ZeroAbove D d ∧ Truncated D d ∧ WeakLimitThrough A L D d := by
  obtain ⟨D,⟨hz,_,w⟩,_⟩ := h.recover hc hb (ha.mono fun _ e => e.spectral)
  exact ⟨D,⟨hz,w.truncated ha,w⟩,fun _ e => ZeroAbove.unique e.1 hz (WeakLimitThrough.unique e.2.2 w)⟩

theorem EntryLimits.diagonal [L.NeBot] (h : EntryLimits A L V R) (hc : CoversOrders R (2*d))
    (hd : DiagonalThrough A d) (ha : ∀ i, Truncated (A i) (2*d)) :
    ∃! D : Kernels r, ZeroAbove D (2*d) ∧ Truncated D (2*d) ∧ WeakLimitThrough A L D (2*d) :=
  h.truncated hc ((truncated_bounds_iff ha).mp hd) (Eventually.of_forall ha)

variable {S : ℕ → Kernels r}

theorem truncated_limits_iff (ha : ∀ k, Truncated (S k) (2*d))
    (V : Windows (Index r)) (hc : CoversOrders R (2*d)) (hr : ∀ n m, R n m → n+m ≤ 2*d) :
    (DiagonalThrough S d ∧ EntryLimits S atTop V R) ↔
      ∃ D : Kernels r, WeakThrough S D (2*d) := by
  constructor
  · rintro ⟨hd,he⟩
    obtain ⟨D,⟨_,_,w⟩,_⟩ := he.diagonal hc hd ha
    exact ⟨D,w⟩
  rintro ⟨D,w⟩
  have hw : WeakLimitThrough S atTop D (2*d) := w
  exact ⟨ProductBoundsThrough.diagonal (WeakThrough.bounds w),
    fun s t h => ⟨_,hw.entries V hr s t h⟩⟩

theorem balanced_recovery_iff (ha : ∀ k, Truncated (S k) (2*d)) (V : Windows (Index r)) :
    (DiagonalThrough S d ∧ EntryLimits S atTop V (Balanced (2*d))) ↔
      ∃ D : Kernels r, WeakThrough S D (2*d) :=
  truncated_limits_iff ha V (balanced_covers _) fun _ _ h => h.1

end TensorWightman.QFT.ComponentData
