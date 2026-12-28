module

public import TensorWightman.Evaluation
public import TensorWightman.Convolution

@[expose] public section

/-!
# Differentiating the translate of a joint Schwartz test

The test-space integral is built with the Schwartz seminorms.
Interchange with every scalar distribution identifies the integral
of a Hilbert-valued derivative. The final derivative is strong.
-/

noncomputable section
open MeasureTheory Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate Interval

namespace TensorWightman.QFT.JointVacuum
open Profile Tube SchwartzIntegral

variable {n : ℕ} (F : JointTest n) (v : Positions n)

/-- Directional derivative with the sign of the pullback F(x-tv). -/
def rate (v : Positions n) : JointTest n →L[ℂ] JointTest n :=
  LineDeriv.lineDerivOpCLM ℂ (SchwartzMap _ ℂ) (-v)

lemma shift_rate (x : Positions n) (s : ℝ) :
    HasDerivAt (fun t : ℝ => translateTest (t • v) F x)
      (translateTest (s • v) (rate v F) x) s := by
  have ht := (((hasDerivAt_id' s).smul_const v).neg.const_add x)
  simp only [one_smul] at ht
  rw [translateTest_apply,rate,LineDeriv.lineDerivOpCLM_apply,SchwartzMap.lineDerivOp_apply_eq_fderiv]
  exact (F.differentiable _).hasFDerivAt.comp_hasDerivAt s ht

lemma shift_path : Continuous (fun t : ℝ => translateTest (t • v) F) :=
  (translate_continuous F).comp (continuous_id.smul continuous_const)

lemma shift_integral_le (T : JointTest n →L[ℂ] ℂ) {a b : ℝ} (hab : a ≤ b) :
    (∫ t in a..b, T (translateTest (t • v) (rate v F))) =
      T (translateTest (b • v) F) - T (translateTest (a • v) F) := by
  have hc := shift_path (rate v F) v
  have h : SummableTests (volume.restrict (Ioc a b))
      (fun t : ℝ => translateTest (t • v) (rate v F)) :=
    ⟨hc,fun k j => (((sn_cont k j).comp hc).continuousOn.integrableOn_Icc).mono_set
      Ioc_subset_Icc_self⟩
  have he : h.test = translateTest (b • v) F - translateTest (a • v) F := by
    apply SchwartzMap.ext
    intro x
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := a) (b := b) (f := fun t : ℝ => translateTest (t • v) F x)
      (f' := fun t : ℝ => translateTest (t • v) (rate v F) x)
      (fun t _ => shift_rate F v x t)
      (((TensorWightman.pointEvaluation x).continuous.comp hc).intervalIntegrable a b)
    rw [intervalIntegral.integral_of_le hab] at hi
    exact hi
  rw [intervalIntegral.integral_of_le hab,← interchange h T,he,map_sub]

lemma shift_integral (T : JointTest n →L[ℂ] ℂ) (a b : ℝ) :
    (∫ t in a..b, T (translateTest (t • v) (rate v F))) =
      T (translateTest (b • v) F) - T (translateTest (a • v) F) := by
  rcases le_total a b with h|h
  · exact shift_integral_le F v T h
  rw [intervalIntegral.integral_symm,shift_integral_le F v T h,neg_sub]

theorem strong_rate {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (T : JointTest n →L[ℂ] E) (s : ℝ) :
    HasDerivAt (fun t : ℝ => T (translateTest (t • v) F))
      (T (translateTest (s • v) (rate v F))) s := by
  have hc := T.continuous.comp (shift_path (rate v F) v)
  let f (t : ℝ) := T (translateTest (t • v) F)
  let g (t : ℝ) := T (translateTest (t • v) (rate v F))
  have he (t : ℝ) : f t = (∫ r in (0:ℝ)..t, g r) + f 0 := by
    apply eq_add_of_sub_eq
    apply ext_inner_left ℂ
    intro w
    have hi := (innerSL ℂ w).intervalIntegral_comp_comm
      (hc.intervalIntegrable 0 t (μ := volume))
    rw [inner_sub_right]
    exact (shift_integral F v ((innerSL ℂ w).comp T) 0 t).symm.trans hi
  change HasDerivAt f (g s) s
  rw [funext he]
  exact (hc.integral_hasStrictDerivAt 0 s).hasDerivAt.add_const (f 0)

end TensorWightman.QFT.JointVacuum
