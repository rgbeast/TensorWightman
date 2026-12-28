module

public import TensorWightman.TruncatedAxioms

@[expose] public section

/-!
# Diagonal bounds with only a finite positive form

The two-block estimate only uses the matrix of the selected packets.
In particular a hierarchy need not have a positive extension.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.ComponentData
open Profile Tube JointVacuum Reconstruction
open Fields (Index)
open Corr (SpaceTest)

variable {I : Type} {Tag : Type} {r : Tag → ℕ} {A : I → Kernels r} {D : Kernels r}
    {P : ℕ → Prop} {d : ℕ}

theorem PositiveOn.pair (h : PositiveOn D P) (l m : ComponentList r)
    (hl : P l.length) (hm : P m.length) :
    0 ≤ (read D (adjointList l ++ l)).re ∧ 0 ≤ (read D (adjointList m ++ m)).re ∧
    ‖read D (adjointList l ++ m)‖ ^ 2 ≤
      (read D (adjointList l ++ l)).re * (read D (adjointList m ++ m)).re := by
  let K (a b : SelectedPackets r P) := mixed D a.val b.val
  let X : Realization K := ((matrix_iff K).mp h).realize
  let v (p : ComponentList r) (hp : P p.length) := X.vectors.ket ⟨(packet p).position,hp⟩
  have he (p q : ComponentList r) (hp : P p.length) (hq : P q.length) :
      ⟪v p hp,v q hq⟫_ℂ = read D (adjointList p ++ q) :=
    (X.vectors.gram _ _).trans (mixed_read D p q)
  have hd (p : ComponentList r) (hp : P p.length) :
      (read D (adjointList p ++ p)).re = ‖v p hp‖^2 := by
    rw [← he p p hp hp]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) (v p hp)
  rw [hd l hl,hd m hm,← he l m hl hm,← mul_pow]
  exact ⟨sq_nonneg _,sq_nonneg _,pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) _⟩

theorem DiagonalThrough.of_positive (h : DiagonalThrough A d)
    (ha : ∀ k, PositiveOn (A k) (· ≤ d)) : ProductBoundsThrough A (2*d) := by
  intro n hn i f
  let l := wordAt i f
  have hl : l.length = n := List.length_ofFn
  have ha' : (adjointList (l.take d)).length ≤ d := by
    rw [adjointList,List.length_map,List.length_reverse,List.length_take]
    exact min_le_left _ _
  have hb : (l.drop d).length ≤ d := by rw [List.length_drop,hl]; omega
  obtain ⟨B,hB⟩ := h _ ha'
  obtain ⟨C,hC⟩ := h _ hb
  refine ⟨Real.sqrt (B*C),fun k => Real.le_sqrt_of_sq_le ?_⟩
  obtain ⟨hp,hq,hm⟩ := PositiveOn.pair (ha k) _ _ ha' hb
  have hh := hm.trans (mul_le_mul (hB k) (hC k) hq (hp.trans (hB k)))
  rw [adjoint_twice,List.take_append_drop] at hh
  rw [← read_wordAt]
  exact hh

theorem Truncated.positive (h : Truncated D (2*d)) : PositiveOn D (· ≤ d) := by
  exact PositiveOn.mono h.positivity (by intro n hn; omega)

theorem truncated_bounds_iff (ha : ∀ k, Truncated (A k) (2*d)) :
    DiagonalThrough A d ↔ ProductBoundsThrough A (2*d) :=
  ⟨fun h => DiagonalThrough.of_positive h (fun k => (ha k).positive),ProductBoundsThrough.diagonal⟩

end TensorWightman.QFT.ComponentData
