module

public import TensorWightman.LocalUniqueness

@[expose] public section

/-!
# Real local determination on a countable set of product tests

The same set of tests works for any number of different realizations.
It suffices to compare one coefficient at a time, even for different
families of fields. No values of a distribution at points are used.
-/

noncomputable section
open MeasureTheory Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT
open Profile Reconstruction JointVacuum
open Corr (SpaceTest)

namespace Reeh.SuffixBoundary
variable {L K : Type} {c : Words L → ℂ}

def rename (p : K → L) (l : Words K) : Words L := l.map (fun a => (p a.1,a.2))

lemma rename_at {n : ℕ} (p : K → L) (i : Fin n → K) (f : Fin n → SpaceTest) :
    rename p (wordAt i f) = wordAt (p ∘ i) f := by
  simp only [rename,wordAt,List.map_ofFn,comp_def]

lemma rename_shift (p : K → L) (x : H4) (r : Words K) :
    rename p (shiftWord x r) = shiftWord x (rename p r) := by
  simp only [rename,shiftWord,List.map_map,comp_def]

theorem pull (h : SuffixBoundary c) (p : K → L) : SuffixBoundary (c ∘ rename p) where
  slot := by
    intro l r i
    simp only [comp_apply,rename,List.map_append,List.map_cons]
    exact h.slot _ _ _
  boundary := by
    intro l r x a ha
    have he (l k : Words K) : rename p (l ++ k) = rename p l ++ rename p k :=
      List.map_append
    simp only [comp_apply,he,rename_shift]
    exact h.boundary _ _ _ _ ha

theorem add (h : SuffixBoundary c) {b : Words L → ℂ} (k : SuffixBoundary b) :
    SuffixBoundary (fun l => c l + b l) where
  slot := by
    intro l r i
    obtain ⟨F,hF⟩ := h.slot l r i
    obtain ⟨G,hG⟩ := k.slot l r i
    exact ⟨F+G,fun f => congrArg₂ (·+·) (hF f) (hG f)⟩
  boundary := fun l r x a ha => (h.boundary l r x a ha).add (k.boundary l r x a ha)

theorem smul (h : SuffixBoundary c) (z : ℂ) : SuffixBoundary (fun l => z * c l) where
  slot := by
    intro l r i
    obtain ⟨F,hF⟩ := h.slot l r i
    exact ⟨z • F,fun f => congrArg (z*·) (hF f)⟩
  boundary := fun l r x a ha => (h.boundary l r x a ha).mul z

end Reeh.SuffixBoundary

namespace JointVacuum
open Reeh (SuffixBoundary smears)
open Metric
variable {n : ℕ} {T S : JointTest n →L[ℂ] ℂ} {U : Set (Positions n)} {N : ℕ}

/-- A product restriction admitting scalar boundary values under
translation of each suffix. The witness need not be a positive theory. -/
def HasSuffixBoundary (T : JointTest n →L[ℂ] ℂ) : Prop :=
  ∃ (L : Type) (c : Words L → ℂ) (i : Fin n → L),
    SuffixBoundary c ∧ ∀ f, c (wordAt i f) = T (product f)

/-- Products of normalized nonnegative real test functions, with joint
support inside the specified open set. -/
def localTests (U : Set (Positions n)) (N : ℕ) : Set (JointTest n) :=
  {F | (∃ f : Fin n → SpaceTest, (∀ k, f k ∈ Cluster.samples N) ∧ product f = F) ∧
    tsupport F ⊆ U}

theorem countable_tests (U : Set (Positions n)) (N : ℕ) : (localTests U N).Countable := by
  let : Countable (Cluster.samples N) := Cluster.samples_countable N
  refine (countable_range (fun q : Fin n → Cluster.samples N =>
    product (fun k => (q k).1))).mono ?_
  rintro _ ⟨⟨f,hf,rfl⟩,_⟩
  exact ⟨fun k => ⟨f k,hf k⟩,rfl⟩

lemma product_compact (f : Fin n → SpaceTest) (hf : ∀ k, HasCompactSupport ⇑(f k)) :
    HasCompactSupport ⇑(product f) := by
  have ht := isCompact_pi_infinite (X := fun _ : Fin n => H4)
    (s := fun k => tsupport (f k)) (fun k => hf k)
  exact ht.of_isClosed_subset (isClosed_tsupport _) fun _ hx k => product_support f k hx

theorem localTests_shape {F : JointTest n} (hf : F ∈ localTests U N) :
    HasCompactSupport ⇑F ∧ tsupport F ⊆ U ∧
    ∃ f : Fin n → SpaceTest, product f = F ∧ ∀ k,
      (∀ x, (f k x).im = 0 ∧ 0 ≤ (f k x).re) ∧ (∫ x, f k x) = 1 := by
  obtain ⟨⟨f,h,rfl⟩,hs⟩ := hf
  exact ⟨product_compact f (fun k => (Cluster.samples_shape (h k)).1),
    hs,f,rfl,fun k => (Cluster.samples_shape (h k)).2⟩

namespace HasSuffixBoundary
theorem sub (h : HasSuffixBoundary T) (k : HasSuffixBoundary S) : HasSuffixBoundary (T-S) := by
  obtain ⟨L,b,i,hb,hi⟩ := h
  obtain ⟨K,c,j,hc,hj⟩ := k
  refine ⟨L × K,_,fun m => (i m,j m),(hb.pull Prod.fst).sub (hc.pull Prod.snd),?_⟩
  intro f
  simp only [comp_apply,SuffixBoundary.rename_at]
  exact congrArg₂ (·-·) (hi f) (hj f)

theorem smul (h : HasSuffixBoundary T) (z : ℂ) : HasSuffixBoundary (z • T) := by
  obtain ⟨L,b,i,hb,hi⟩ := h
  exact ⟨L,_,i,hb.smul z,fun f => congrArg (z*·) (hi f)⟩

theorem zero (n : ℕ) : HasSuffixBoundary (0 : JointTest n →L[ℂ] ℂ) := by
  refine ⟨Unit,fun _ => 0,fun _ => (),⟨?_,?_⟩,fun _ => rfl⟩
  · exact fun _ _ _ => ⟨0,fun _ => rfl⟩
  · exact fun _ _ _ _ _ => Reeh.boundary_zero

theorem add (h : HasSuffixBoundary T) (k : HasSuffixBoundary S) : HasSuffixBoundary (T+S) := by
  obtain ⟨L,b,i,hb,hi⟩ := h
  obtain ⟨K,c,j,hc,hj⟩ := k
  refine ⟨L × K,_,fun m => (i m,j m),(hb.pull Prod.fst).add (hc.pull Prod.snd),?_⟩
  intro f
  simp only [comp_apply,SuffixBoundary.rename_at]
  exact congrArg₂ (·+·) (hi f) (hj f)

theorem sum {I : Type} [Fintype I] {F : I → JointTest n →L[ℂ] ℂ}
    (h : ∀ i, HasSuffixBoundary (F i)) : HasSuffixBoundary (∑ i, F i) := by
  classical
  suffices ∀ s : Finset I, HasSuffixBoundary (∑ i ∈ s, F i) from this _
  intro s
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty]; exact zero n
  | @insert a s ha ih => rw [Finset.sum_insert ha]; exact (h a).add ih

theorem vanish (h : HasSuffixBoundary T) (hu : IsOpen U) (hne : U.Nonempty)
    (hz : ∀ F ∈ localTests U N, T F = 0) : T = 0 := by
  obtain ⟨L,c,i,hc,hi⟩ := h
  obtain ⟨x,hx⟩ := hne
  obtain ⟨d,hd,hU⟩ := Metric.isOpen_iff.mp hu x hx
  let V := fun k => ball (x k) d
  have hv : ∀ k, IsOpen (V k) := fun _ => isOpen_ball
  have hn : ∀ k, (V k).Nonempty := fun _ => nonempty_ball.mpr hd
  have he (f : Fin n → SpaceTest) (hf : ∀ k, f k ∈ smears (V k) N) :
      c ([] ++ wordAt i f) = 0 := by
    rw [List.nil_append,hi]
    refine hz _ ⟨⟨f,fun k => (hf k).1,rfl⟩,?_⟩
    intro y hy
    apply hU
    exact (dist_pi_lt_iff hd).mpr (fun k => (hf k).2 (product_support f k hy))
  apply product_ext
  intro f
  rw [← hi]
  exact hc.windows [] i V (fun _ => N) hv hn he f

theorem determine (h : HasSuffixBoundary T) (k : HasSuffixBoundary S) (hu : IsOpen U)
    (hne : U.Nonempty) (he : ∀ F ∈ localTests U N, T F = S F) : T = S :=
  sub_eq_zero.mp ((h.sub k).vanish (N := N) hu hne fun F hf => sub_eq_zero.mpr (he F hf))

theorem nonzero_iff (h : HasSuffixBoundary T) (hu : IsOpen U) (hne : U.Nonempty) (N : ℕ) :
    T ≠ 0 ↔ ∃ F ∈ localTests U N, T F ≠ 0 := by
  constructor
  · intro ht
    by_contra! hn
    exact ht (h.vanish hu hne hn)
  · rintro ⟨F,_,hf⟩ rfl
    exact hf rfl

end HasSuffixBoundary
end JointVacuum
end TensorWightman.QFT
