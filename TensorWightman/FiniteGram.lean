module

public import TensorWightman.EuclideanRows

@[expose] public section

/-!
# Truncated reflection matrices

The Gram matrix of rational Euclidean vectors of orders at most d
determines all joint Wightman distributions through order 2d and is
determined by them. Each component tuple may have its own arbitrary
nonempty open positive-time window. There is no density assumption
on the truncated families in the full Hilbert spaces.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.ComponentData
open Profile Tube JointVacuum EuclideanStates
open Fields (Index)
open Corr (SpaceTest)

variable {Tag : Type} {r : Tag → ℕ} {D B : Kernels r} {n d : ℕ}

lemma adjoint_twice (l : ComponentList r) : adjointList (adjointList l) = l := by
  simp [adjointList,← List.map_reverse,List.map_map,comp_def,Corr.adj_involutive]

namespace WightmanAxioms
variable (h : WightmanAxioms D) (k : WightmanAxioms B) (V : Windows (Index r))

include h in
lemma read_at (i : Fin n → Index r) (f : Fin n → SpaceTest) :
    read D (wordAt i f) = D i (product f) := by
  have hm := OperatorTheory.onCore_matches h.represents
  exact (hm.values _).symm.trans (hm.products i f)

theorem gram_words_iff :
    h.GramThrough k V d ↔ ∀ l m : ComponentList r, l.length ≤ d → m.length ≤ d →
      read D (adjointList l ++ m) = read B (adjointList l ++ m) := by
  constructor
  · intro he l m hl hm
    rw [← h.word_inner,← k.word_inner]
    apply (h.rows_iff k V d _ _).mp _ m hm
    intro t ht
    conv_lhs => rw [← inner_conj_symm]
    conv_rhs => rw [← inner_conj_symm]
    apply congrArg (starRingEnd ℂ)
    apply (h.rows_iff k V d _ _).mp _ l hl
    intro s hs
    rw [← h.gram_value,← k.gram_value]
    exact he t s ht hs
  intro he s t hs ht
  rw [h.gram_value,k.gram_value]
  apply (h.rows_iff k V d _ _).mpr _ t ht
  intro m hm
  conv_lhs => rw [← inner_conj_symm]
  conv_rhs => rw [← inner_conj_symm]
  apply congrArg (starRingEnd ℂ)
  apply (h.rows_iff k V d _ _).mpr _ s hs
  intro l hl
  rw [h.word_inner,k.word_inner]
  exact he m l hm hl

theorem gram_through_iff :
    h.GramThrough k V d ↔ SameThrough D B (2*d) := by
  rw [h.gram_words_iff k V]
  constructor
  · intro he n hn i
    apply product_ext
    intro f
    let l := wordAt i f
    have hl : l.length = n := List.length_ofFn
    have ha : (adjointList (l.take d)).length ≤ d := by
      rw [adjointList,List.length_map,List.length_reverse,List.length_take]
      exact min_le_left _ _
    have hb : (l.drop d).length ≤ d := by rw [List.length_drop,hl]; omega
    have hh := he _ _ ha hb
    rw [adjoint_twice,List.take_append_drop] at hh
    exact (h.read_at i f).symm.trans (hh.trans (k.read_at i f))
  intro he l m hl hm
  apply he.read_eq
  rw [List.length_append,adjointList,List.length_map,List.length_reverse]
  omega

theorem gram_identities {I : Type} [Fintype I] {p : I → ComponentList r} {c : I → ℂ}
    (he : h.GramThrough k V d) (hp : ∀ i, Cluster.Compact (p i))
    (hl : ∀ i, (p i).length ≤ d) :
    Identity D p c ↔ Identity B p c :=
  SameThrough.identities ((h.gram_through_iff k V).mp he) h k hp (fun i j => by
    have := hl i
    have := hl j
    omega)

end WightmanAxioms
end TensorWightman.QFT.ComponentData
