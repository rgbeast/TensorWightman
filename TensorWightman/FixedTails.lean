module

public import TensorWightman.GrowingCluster
public import TensorWightman.FixedOrders

/-!
# Limits of growing truncations with one fixed event per nonempty left block

Bounds can start on an order-dependent member
of a filter, with a common member for all words through that degree.
The first two arguments reuse the tail restriction and assembly proofs of
EntryLimits.tail and EntryLimits.growing with the indicated changes.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open TensorWightman TensorWightman.QFT TensorWightman.QFT.ComponentData
open Profile Tube Multi JointVacuum EuclideanStates
open _root_.TensorWightman.QFT.Fields (Index)
namespace TensorWightman.QFT.FixedTails

variable {S I : Type} {r : S → ℕ} {A : I → Kernels r}
    {L : Filter I} {d : ℕ} {V : Windows (Index r)} {R : ℕ → ℕ → Prop}
    {x : Reference V}

theorem on_filter [L.NeBot] (h : FixedLimits A L x R) (hc : CoversOrders R (2*d))
    (hd : DiagonalTail A L d) (ha : ∀ᶠ i in L, Truncated (A i) (2*d)) :
    ∃! D : Kernels r, ZeroAbove D (2*d) ∧ Truncated D (2*d) ∧ WeakLimitThrough A L D (2*d) := by
  obtain ⟨B,he,hb,ht⟩ := hd.restrict ha
  have he' : FixedLimits B L x R := by
    intro s t hr hs
    obtain ⟨z,hz⟩ := h s t hr hs
    refine ⟨z,hz.congr' ?_⟩
    filter_upwards [he] with i hi
    rw [hi]
  obtain ⟨D,⟨hz,hk,w⟩,_⟩ := he'.recover hc ((truncated_bounds_iff ht).mp hb)
    (Eventually.of_forall ht)
  have hw : WeakLimitThrough A L D (2*d) := by
    intro n hn i F
    refine (w hn i F).congr' ?_
    filter_upwards [he] with j hj
    rw [hj]
  exact ⟨D,⟨hz,hk,hw⟩,fun _ k => ZeroAbove.unique k.1 hz (WeakLimitThrough.unique k.2.2 hw)⟩

/-- The inputs may be genuine truncations at every finite stage.
No pointwise convergence, cluster test or countability is used. -/
theorem ultra (u : Ultrafilter I) (ha : Growing A u) (hd : ∀ d, DiagonalTail A u d) :
    ∃! D : Kernels r, Kinematics D ∧ WeakLimit A u D := by
  have part (d : ℕ) : ∃ D : Kernels r, WeakLimitThrough A u D (2*d) := by
    obtain ⟨B,he,hb,ht⟩ := (hd d).restrict (ha (2*d))
    obtain ⟨D,_,w⟩ := ProductBoundsThrough.ultralimit ((truncated_bounds_iff ht).mp hb) u
    refine ⟨D,?_⟩
    intro n hn i F
    refine (w hn i F).congr' ?_
    filter_upwards [he] with j hj
    rw [hj]
  choose D hD using part
  let B : Kernels r := fun {n} => @D n n
  have hw : WeakLimit A u B := fun {n} i F => hD n (by omega) i F
  exact ⟨B,⟨hw.growing ha,hw⟩,fun _ k => WeakLimit.unique k.2 hw⟩

theorem ultra_of_le {u : Ultrafilter I} (hu : ↑u ≤ L) (ha : Growing A L)
    (hd : ∀ d, DiagonalTail A L d) :
    ∃! D : Kernels r, Kinematics D ∧ WeakLimit A u D := by
  refine ultra u (fun d => (ha d).filter_mono hu) ?_
  intro d
  obtain ⟨s,hs,hm⟩ := hd d
  exact ⟨s,hu hs,hm⟩

theorem determination [L.NeBot] (ha : Growing A L) (hd : ∀ d, DiagonalTail A L d)
    (x : Reference V) (hc : ∀ d, CoversOrders R d) :
    FixedLimits A L x R ↔ ∃! D : Kernels r, Kinematics D ∧ WeakLimit A L D := by
  constructor
  · intro h
    choose D hD using fun d => (on_filter h (hc (2*d)) (hd d) (ha (2*d))).exists
    let B : Kernels r := fun {n} => @D n n
    have hw : WeakLimit A L B := fun {n} i F => (hD n).2.2 (by omega) i F
    exact ⟨B,⟨hw.growing ha,hw⟩,fun _ k => WeakLimit.unique k.2 hw⟩
  · rintro ⟨D,⟨_,h⟩,_⟩ s t hr _
    exact ⟨_,h.all_entries V R s t hr⟩

theorem reconstruction [L.NeBot] (ha : Growing A L) (hd : ∀ d, DiagonalTail A L d)
    (x : Reference V) (hc : ∀ d, CoversOrders R d) :
    (FixedLimits A L x R ∧ FrequentCluster A L V) ↔
      ∃! D : Kernels r, WightmanAxioms D ∧ WeakLimit A L D := by
  constructor
  · rintro ⟨he,hg⟩
    obtain ⟨D,⟨hk,w⟩,_⟩ := (determination ha hd x hc).mp he
    have h := (window_cluster_iff V).mpr ⟨hk,(w.cluster_iff V).mp hg⟩
    exact ⟨D,⟨h,w⟩,fun _ k => WeakLimit.unique k.2 w⟩
  · rintro ⟨D,⟨h,w⟩,_⟩
    exact ⟨fun s t hr _ => ⟨_,w.all_entries V R s t hr⟩,
      (w.cluster_iff V).mpr ((window_cluster_iff V).mp h).2⟩

/-- For sequences, bounds are necessary as well as sufficient. -/
theorem sequence_iff {X : ℕ → Kernels r} (ha : Growing X atTop) (x : Reference V) :
    (DiagonalBounds X ∧ FixedLimits X atTop x Staircase ∧ FrequentCluster X atTop V) ↔
      ∃! D : Kernels r, WightmanAxioms D ∧ WeakLimit X atTop D := by
  constructor
  · rintro ⟨hd,h⟩
    exact (reconstruction ha (hd.tail atTop) x staircase_covers).mp h
  · intro h
    obtain ⟨D,_,w⟩ := h.exists
    exact ⟨w.diagonal,(reconstruction ha (w.diagonal.tail atTop) x staircase_covers).mpr h⟩

/-- An eventual bound at each sufficiently large fixed displacement works
along every finer ultrafilter. A frequent bound in the original filter
need not pass to a specified ultrafilter. -/
def TailCluster (A : I → Kernels r) (L : Filter I) (V : Windows (Index r)) : Prop :=
  ∀ {n : ℕ} (i : Fin n → Index r) (p q : (V i).Nodes) (ε : ℝ), 0 < ε →
    ∀ᶠ k in atTop, ∀ᶠ j in L, ‖defect (A j) ⟨n,i,(V i).test p⟩ ⟨n,i,(V i).test q⟩ k‖ < ε

theorem clustered {u : Ultrafilter I} (hu : ↑u ≤ L) (ha : Growing A L)
    (hd : ∀ d, DiagonalTail A L d) (hc : TailCluster A L V) :
    ∃! D : Kernels r, WightmanAxioms D ∧ WeakLimit A u D := by
  obtain ⟨D,⟨hk,w⟩,_⟩ := ultra_of_le hu ha hd
  have hf : FrequentCluster A u V := by
    intro n i p q ε hε
    filter_upwards [hc i p q ε hε] with k h
    exact (h.filter_mono hu).frequently
  have hw := (window_cluster_iff V).mpr ⟨hk,(w.cluster_iff V).mp hf⟩
  exact ⟨D,⟨hw,w⟩,fun _ k => WeakLimit.unique k.2 w⟩

end TensorWightman.QFT.FixedTails
