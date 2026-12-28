module

public import TensorWightman.HeatGap
public import TensorWightman.OrderedAxioms

@[expose] public section

/-!
# Testing a bounded quadratic form on a total family

The matrix criterion allows arbitrary finite lists of vectors, including
repetitions. For the heat bound the verification takes place on the full
Hilbert space after projecting both arguments off the vacuum.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT
open Profile Reconstruction

variable {I : Type} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

namespace Reconstruction
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G]

lemma sum_pair {α : Type} (s : Finset α) (v : α → G) (c : α → ℂ) (A B : G →L[ℂ] E) :
    (∑ i ∈ s, ∑ j ∈ s, conj (c i) * c j * ⟪A (v i),B (v j)⟫_ℂ) =
      ⟪A (∑ i ∈ s, c i • v i),B (∑ i ∈ s, c i • v i)⟫_ℂ := by
  rw [map_sum,map_sum,sum_inner]
  simp only [map_smul,inner_sum,inner_smul_left,inner_smul_right,mul_assoc,mul_left_comm]

theorem matrix_closure (v : I → G) (A B : G →L[ℂ] E) :
    MatrixPositive (fun i j => ⟪A (v i),B (v j)⟫_ℂ) ↔
    ∀ u ∈ (Submodule.span ℂ (range v)).topologicalClosure,
      0 ≤ (⟪A u,B u⟫_ℂ).re ∧ (⟪A u,B u⟫_ℂ).im = 0 := by
  constructor
  · intro h u hu
    have hc : Continuous (fun x => ⟪A x,B x⟫_ℂ) := A.continuous.inner B.continuous
    let S := {x | 0 ≤ (⟪A x,B x⟫_ℂ).re ∧ (⟪A x,B x⟫_ℂ).im = 0}
    have hs : IsClosed S := (isClosed_le continuous_const (Complex.continuous_re.comp hc)).inter
      (isClosed_eq (Complex.continuous_im.comp hc) continuous_const)
    refine (closure_minimal ?_ hs) hu
    intro x hx
    obtain ⟨c,rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
      (show x ∈ Submodule.span ℂ (range v) from hx)
    obtain ⟨a,ha,he⟩ := h c.support id c
    simp only [id_eq] at he
    rw [sum_pair _ v c A B] at he
    change 0 ≤ (⟪A (c.sum _),B (c.sum _)⟫_ℂ).re ∧ _
    simp only [Finsupp.sum,he,Complex.ofReal_re,Complex.ofReal_im,ha,and_self]
  intro h α s a c
  rw [sum_pair _ (fun i => v (a i)) c A B]
  let u := ∑ i ∈ s, c i • (v ∘ a) i
  have hu : u ∈ (Submodule.span ℂ (range v)).topologicalClosure :=
    Submodule.le_topologicalClosure _ (Submodule.sum_mem _ (fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨a i,rfl⟩)))
  refine ⟨_,(h u hu).1,?_⟩
  exact Complex.ext rfl (h u hu).2

theorem matrix_total {v : I → E} (ht : Last.Total v) (A B : E →L[ℂ] E) :
    MatrixPositive (fun i j => ⟪A (v i),B (v j)⟫_ℂ) ↔
    ∀ u, 0 ≤ (⟪A u,B u⟫_ℂ).re ∧ (⟪A u,B u⟫_ℂ).im = 0 := by
  rw [matrix_closure]
  exact ⟨fun h u => h u (ht u),fun h u _ => h u⟩

end Reconstruction

namespace Last.Data
variable [CompleteSpace E] (d : Data E) {s : ℝ}

def difference (s b : ℝ) : E →L[ℂ] E :=
  ((Real.exp (-(s*b)) : ℂ) • ContinuousLinearMap.id ℂ E - d.heat s).comp d.o.Q

theorem difference_apply (u v : E) (s b : ℝ) :
    ⟪d.o.Q u,d.difference s b v⟫_ℂ =
      (Real.exp (-(s*b)) : ℂ) * ⟪d.o.Q u,d.o.Q v⟫_ℂ -
        ⟪d.o.Q u,d.heat s (d.o.Q v)⟫_ℂ := by
  change ⟪d.o.Q u, (Real.exp (-(s*b)) : ℂ) • (d.o.Q v) - d.heat s (d.o.Q v)⟫_ℂ = _
  rw [inner_sub_right,inner_smul_right]

theorem difference_nonneg (hs : 0 ≤ s) (b : ℝ) :
    d.UpperHeat s b ↔ ∀ u, 0 ≤ (⟪d.o.Q u,d.difference s b u⟫_ℂ).re ∧
      (⟪d.o.Q u,d.difference s b u⟫_ℂ).im = 0 := by
  rw [d.centered_iff]
  refine forall_congr' fun u => ?_
  have he : ⟪d.o.Q u,d.o.Q u⟫_ℂ = (↑(‖d.o.Q u‖^2) : ℂ) := by
    rw [Complex.ofReal_pow,inner_self_eq_norm_sq_to_K]
    rfl
  rw [d.difference_apply,he,d.heat_laplace hs,← Complex.ofReal_mul,
    ← Complex.ofReal_sub,Complex.ofReal_re,Complex.ofReal_re,Complex.ofReal_im,sub_nonneg]
  exact (and_iff_left rfl).symm

theorem heat_matrix_iff {v : I → E} (ht : Last.Total v) (hs : 0 < s) (b : ℝ) :
    d.J.projection {p | p 3 ∈ Ioo 0 b} = 0 ↔
      MatrixPositive (fun i j => ⟪d.o.Q (v i),d.difference s b (v j)⟫_ℂ) := by
  rw [matrix_total ht,d.heat_gap_iff hs,d.difference_nonneg hs.le]

end Last.Data
end TensorWightman.QFT
