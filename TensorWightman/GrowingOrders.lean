module

public import TensorWightman.TruncatedRecovery

@[expose] public section

/-!
# Passing from growing truncations to a full hierarchy

Each fixed order must eventually be available, with no extension
required at any finite stage. The bounds may start on a different
filter set at each order. Clustering is a separate question.
-/

noncomputable section
open Set Function Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.ComponentData
open Profile Tube Multi JointVacuum Reconstruction EuclideanStates
open Fields (Index)

variable {Tag I : Type} {r : Tag → ℕ} {A : I → Kernels r} {D : Kernels r}
    {L : Filter I} {d : ℕ} {V : Windows (Index r)} {R : ℕ → ℕ → Prop}

theorem kinematics_iff_truncated : Kinematics D ↔ ∀ d, Truncated D d := by
  refine ⟨fun h => h.truncated,fun h => ?_⟩
  refine ⟨(h 0).normalized,?_,fun {n} => (h n).covariance le_rfl,
    fun {n} => (h (n+2)).locality le_rfl,fun {n} => (h n).spectrum le_rfl⟩
  intro α s a c
  classical
  let d := s.sup fun i => (a i).size
  have hm (i : α) (hi : i ∈ s) : (a i).size ≤ 2*d/2 := by
    have hk : (a i).size ≤ d := Finset.le_sup (f := fun j => (a j).size) hi
    omega
  let p : α → SelectedPackets r (· ≤ 2*d/2) := fun i =>
    if hi : i ∈ s then ⟨a i,hm i hi⟩ else ⟨vacuum r,Nat.zero_le _⟩
  have he (i : α) (hi : i ∈ s) : (p i).val = a i := by simp [p,hi]
  obtain ⟨b,hb,e⟩ := (h (2*d)).positivity s p c
  refine ⟨b,hb,Eq.trans ?_ e⟩
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  simp only [mixed_ordered,he i hi,he j hj]

def Growing (A : I → Kernels r) (L : Filter I) : Prop :=
  ∀ d, ∀ᶠ i in L, Truncated (A i) d

def DiagonalTail (A : I → Kernels r) (L : Filter I) (d : ℕ) : Prop :=
  ∃ t ∈ L, ∀ l : ComponentList r, l.length ≤ d →
    ∃ C : ℝ, ∀ i ∈ t, (read (A i) (adjointList l ++ l)).re ≤ C

theorem DiagonalBounds.tail (h : DiagonalBounds A) (L : Filter I) (d : ℕ) :
    DiagonalTail A L d := by
  refine ⟨univ,univ_mem,fun l _ => ?_⟩
  obtain ⟨C,hC⟩ := h l
  exact ⟨C,fun i _ => hC i⟩

theorem WeakLimit.growing [L.NeBot] (w : WeakLimit A L D) (h : Growing A L) : Kinematics D :=
  kinematics_iff_truncated.mpr fun d => WeakLimitThrough.truncated (w.through d) (h d)

theorem DiagonalTail.restrict [L.NeBot] (h : DiagonalTail A L d)
    (ha : ∀ᶠ i in L, Truncated (A i) (2*d)) :
    ∃ B : I → Kernels r, B =ᶠ[L] A ∧ DiagonalThrough B d ∧ ∀ i, Truncated (B i) (2*d) := by
  classical
  obtain ⟨t,ht,hb⟩ := h
  let s := {i | i ∈ t ∧ Truncated (A i) (2*d)}
  have hs : s ∈ L := inter_mem ht ha
  obtain ⟨k,hk⟩ := Filter.nonempty_of_mem hs
  let p : I → I := fun i => if i ∈ s then i else k
  have hp (i : I) : p i ∈ s := by
    by_cases hi : i ∈ s <;> simp [p,hi,hk]
  refine ⟨fun i => A (p i),?_,?_,fun i => (hp i).2⟩
  · filter_upwards [hs] with i hi
    simp [p,hi]
  intro l hl
  obtain ⟨C,hC⟩ := hb l hl
  exact ⟨C,fun i => hC _ (hp i).1⟩

theorem EntryLimits.tail [L.NeBot] (h : EntryLimits A L V R) (hc : CoversOrders R (2*d))
    (hd : DiagonalTail A L d) (ha : ∀ᶠ i in L, Truncated (A i) (2*d)) :
    ∃! D : Kernels r, ZeroAbove D (2*d) ∧ Truncated D (2*d) ∧ WeakLimitThrough A L D (2*d) := by
  obtain ⟨B,he,hb,ht⟩ := hd.restrict ha
  have he' : EntryLimits B L V R := by
    intro s t hr
    obtain ⟨z,hz⟩ := h s t hr
    refine ⟨z,hz.congr' ?_⟩
    filter_upwards [he] with i hi
    rw [hi]
  obtain ⟨D,⟨hz,hk,w⟩,_⟩ := he'.diagonal hc hb ht
  have hw : WeakLimitThrough A L D (2*d) := by
    intro n hn i F
    refine (w hn i F).congr' ?_
    filter_upwards [he] with j hj
    rw [hj]
  exact ⟨D,⟨hz,hk,hw⟩,fun _ k => ZeroAbove.unique k.1 hz (WeakLimitThrough.unique k.2.2 hw)⟩

/-- For each total order one pair of lengths suffices. -/
def Staircase (n m : ℕ) : Prop := n ≤ m ∧ m ≤ n+1

lemma staircase_covers (d : ℕ) : CoversOrders Staircase d := by
  intro l hl
  obtain ⟨n,m,he,hr⟩ := balanced_covers d l hl
  exact ⟨n,m,he,hr.2⟩

theorem WeakLimit.all_entries (h : WeakLimit A L D) (V : Windows (Index r))
    (R : ℕ → ℕ → Prop) : EntryLimit A L D V R := by
  intro s t _
  simp_rw [reflectionEntry_eq]
  exact Tendsto.const_mul _ (h _ _)

theorem EntryLimits.growing [L.NeBot] (h : EntryLimits A L V R)
    (hc : ∀ d, CoversOrders R d) (hd : ∀ d, DiagonalTail A L d) (ha : Growing A L) :
    ∃! D : Kernels r, Kinematics D ∧ WeakLimit A L D := by
  choose D hD using (fun d => (h.tail (hc (2*d)) (hd d) (ha (2*d))).exists)
  let B : Kernels r := fun {n} => @D n n
  have hw : WeakLimit A L B := fun {n} i F => (hD n).2.2 (by omega) i F
  exact ⟨B,⟨hw.growing ha,hw⟩,fun _ k => WeakLimit.unique k.2 hw⟩

theorem growing_iff [L.NeBot] (ha : Growing A L)
    (hd : ∀ d, DiagonalTail A L d) (V : Windows (Index r)) :
    EntryLimits A L V Staircase ↔ ∃! D : Kernels r, Kinematics D ∧ WeakLimit A L D := by
  refine ⟨fun h => h.growing staircase_covers hd ha,?_⟩
  rintro ⟨D,⟨_,w⟩,_⟩ s t hr
  exact ⟨_,w.all_entries V Staircase s t hr⟩

variable {S : ℕ → Kernels r}

theorem WeakLimit.diagonal (w : WeakLimit S atTop D) : DiagonalBounds S := by
  intro l
  obtain ⟨C,hC⟩ := (w.lists (adjointList l ++ l)).norm.bddAbove_range
  exact ⟨C,fun k => (Complex.re_le_norm _).trans (hC ⟨k,rfl⟩)⟩

theorem growing_sequence_iff (ha : Growing S atTop) (V : Windows (Index r)) :
    (DiagonalBounds S ∧ EntryLimits S atTop V Staircase) ↔
    ∃! D : Kernels r, Kinematics D ∧ WeakLimit S atTop D := by
  refine ⟨fun ⟨hd,he⟩ => (growing_iff ha (hd.tail atTop) V).mp he,?_⟩
  rintro ⟨D,⟨_,hw⟩,_⟩
  exact ⟨hw.diagonal,fun s t hr => ⟨_,hw.all_entries V Staircase s t hr⟩⟩

end TensorWightman.QFT.ComponentData
