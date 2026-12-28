module

public import TensorWightman.FixedInsertion
public import TensorWightman.TruncatedRecovery

@[expose] public section

/-!
# Finite orders with one fixed event on each nonempty left block

The block degrees need only cover the requested orders. In a nonempty
left block keep the first event at a chosen rational location in its
window. Empty blocks impose no condition. The samples keep all labels.
-/

set_option autoImplicit false
noncomputable section
open Set Function Filter Topology

namespace TensorWightman.QFT.ComponentData
open Profile Tube Multi JointVacuum EuclideanStates
open Lists (Cut)
open Fields (Index)

variable {I : Type} {Tag : Type} {r : Tag → ℕ} {A : I → Kernels r}
    {L : Filter I} {D B : Kernels r} {V : Windows (Index r)}
    {d : ℕ} {R : ℕ → ℕ → Prop}

abbrev Reference (V : Windows (Index r)) := ∀ {n : ℕ} (i : Fin n → Index r), (V i).Nodes

theorem reference_exists (V : Windows (Index r)) : Nonempty (Reference V) := by
  have h {n : ℕ} (i : Fin n → Index r) : Nonempty (V i).Nodes := by
    obtain ⟨x,hx⟩ := (V i).nonempty
    obtain ⟨q,hq⟩ := sample_sequence x
    obtain ⟨j,hj⟩ := (hq.eventually ((V i).isOpen.eventually_mem hx)).exists
    exact ⟨⟨q j,hj⟩⟩
  exact ⟨fun i => Classical.choice (h i)⟩

def FirstFixed (a : Reference V) (s : Sample V) : Prop :=
  ∀ k : Fin s.1, k.val = 0 → s.2.2.val k = (a s.2.1).val k

def FixedLimits (A : I → Kernels r) (L : Filter I) (a : Reference V)
    (R : ℕ → ℕ → Prop) : Prop :=
  ∀ s t : Sample V, R s.1 t.1 → FirstFixed a s →
    ∃ z, Tendsto (fun i => reflectionEntry (A i) s t) L (𝓝 z)

variable {a : Reference V}

theorem weak_of_fixed (hc : CoversOrders R d) (hb : ProductBoundsThrough A d)
    (ha : ∀ᶠ i in L, SpectralThrough (A i) d) (hd : SpectralThrough D d)
    (he : ∀ s t : Sample V, R s.1 t.1 → FirstFixed a s →
      Tendsto (fun i => reflectionEntry (A i) s t) L (𝓝 (reflectionEntry D s t))) :
    WeakLimitThrough A L D d := by
  intro l hl
  obtain ⟨n,m,rfl,hr⟩ := hc l hl
  intro b
  let C := Cut.atLength n m
  obtain ⟨i,j,rfl⟩ := C.join_onto b
  have hw := ha.mono fun z h =>
    And.intro (h.invariant hl (C.join i j)) (h.spectrum hl (C.join i j)).tails
  have step (q : (V i).Nodes) (hq : FirstFixed a ⟨n,i,q⟩) (p : (V j).Nodes) :
      let F := laplaceTest (C.fuse (delta n (embed q.val)) (delta m (embed p.val)))
      Tendsto (fun z => A z (C.join i j) F) L (𝓝 (D (C.join i j) F)) := by
    have h := he ⟨n,i,q⟩ ⟨m,j,p⟩ hr hq
    simp_rw [reflectionEntry_eq] at h
    exact (tendsto_const_smul_iff₀ (reflectionPhase_ne i j)).mp h
  by_cases hn : n = 0
  · apply reflected_limit C (V i) (V j) (hb hl _) hw (hd.invariant hl _) (hd.spectrum hl _).tails
    intro q hq p hp
    exact step ⟨q,hq⟩ (fun k _ => False.elim (by have hk : k.val < n := k.isLt; omega)) ⟨p,hp⟩
  let k : Fin n := ⟨0,by omega⟩
  apply pinned_limit C (V i) (V j) k (x := embed (a i).val) (a i).property
    (hb hl _) hw (hd.invariant hl _) (hd.spectrum hl _).tails
  intro q hq p hp
  let q' : RationalPoints n := fun z => if z = k then (a i).val k else q z
  have e : embed q' = pin k (embed (a i).val k) (embed q) := by
    funext z
    by_cases hz : z = k <;> simp [pin,q',embed,hz]
  rw [← e] at hq ⊢
  refine step ⟨q',hq⟩ ?_ ⟨p,hp⟩
  intro z hz
  have hzk : z = k := Fin.ext hz
  change q' z = (a i).val z
  simp [q',hzk]

theorem fixed_determine (hc : CoversOrders R d) (hb : SpectralThrough B d)
    (hd : SpectralThrough D d) (he : ∀ s t : Sample V, R s.1 t.1 → FirstFixed a s →
      reflectionEntry B s t = reflectionEntry D s t) : SameThrough B D d := by
  have w : WeakThrough (fun _ => B) B d := fun _ _ _ => tendsto_const_nhds
  apply WeakLimitThrough.unique (show WeakLimitThrough (fun _ : ℕ => B) atTop B d from w)
  apply weak_of_fixed (a := a) hc (WeakThrough.bounds w) (Eventually.of_forall fun _ => hb) hd
  intro s t hr hs
  rw [← he s t hr hs]
  exact tendsto_const_nhds

theorem FixedLimits.recover [L.NeBot] (h : FixedLimits A L a R) (hc : CoversOrders R d)
    (hb : ProductBoundsThrough A d) (ha : ∀ᶠ i in L, Truncated (A i) d) :
    ∃! D : Kernels r, ZeroAbove D d ∧ Truncated D d ∧ WeakLimitThrough A L D d := by
  obtain ⟨u,hu⟩ := Ultrafilter.exists_le L
  obtain ⟨D,hz,w⟩ := hb.ultralimit u
  have hd := w.truncated (ha.filter_mono hu)
  let Q (n m : ℕ) := R n m ∧ n+m ≤ d
  have hq : CoversOrders Q d := by
    intro l hl
    obtain ⟨n,m,rfl,hm⟩ := hc l hl
    exact ⟨n,m,rfl,hm,hl⟩
  have hw : WeakLimitThrough A L D d := by
    apply weak_of_fixed (a := a) hq hb (ha.mono fun _ e => e.spectral) hd.spectral
    intro s t hst hs
    obtain ⟨z,ht⟩ := h s t hst.1 hs
    have he := w.entries (R := Q) V (fun _ _ k => k.2) s t hst
    rw [← tendsto_nhds_unique (ht.mono_left hu) he]
    exact ht
  exact ⟨D,⟨hz,hd,hw⟩,fun _ e => ZeroAbove.unique e.1 hz (WeakLimitThrough.unique e.2.2 hw)⟩

theorem fixed_balanced_iff {S : ℕ → Kernels r} (ha : ∀ k, Truncated (S k) (2*d))
    (a : Reference V) :
    (DiagonalThrough S d ∧ FixedLimits S atTop a (Balanced (2*d))) ↔
      ∃ D : Kernels r, WeakThrough S D (2*d) := by
  constructor
  · rintro ⟨hd,he⟩
    obtain ⟨D,⟨_,_,hw⟩,_⟩ := he.recover (balanced_covers _)
      ((truncated_bounds_iff ha).mp hd) (Eventually.of_forall ha)
    exact ⟨D,hw⟩
  rintro ⟨D,hw⟩
  obtain ⟨hd,he⟩ := (balanced_recovery_iff ha V).mpr ⟨D,hw⟩
  exact ⟨hd,fun s t h _ => he s t h⟩

end TensorWightman.QFT.ComponentData
