module

public import TensorWightman.Evaluation
public import TensorWightman.Realization

@[expose] public section

/-!
# Approximation on the joint test space

Translation and convolution of Schwartz functions are constructed
in flat coordinates. The limits below only need weak convergence
against a fixed tempered distribution.
-/

noncomputable section
open MeasureTheory Function Filter Topology Set Metric
open scoped Real InnerProductSpace RealInnerProductSpace FourierTransform

namespace TensorWightman.QFT.JointVacuum
open Profile Tube Residual

variable {n : ℕ}

section FlatShift
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]

abbrev ft : SchwartzMap H ℂ ≃L[ℂ] SchwartzMap H ℂ :=
  FourierTransform.fourierCLE ℂ (SchwartzMap _ ℂ)

private lemma ft_value (f : SchwartzMap H ℂ) (x : H) :
    ft f x = ∫ p, mode (-x) p * f p := by
  rw [ft,FourierTransform.fourierCLE_apply,SchwartzMap.fourier_coe,Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards with p
  simp only [mode,inner_neg_left,real_inner_comm x p,neg_mul,mul_neg,smul_eq_mul]

private lemma slide (f : SchwartzMap H ℂ) (a : H) :
    ft (Modulation.shift (K := waves (.refl ℝ H)) (waves_re _)
      (ft.symm f) a) = translateTest a f := by
  let g := ft.symm f
  have he : ft g = f := ft.apply_symm_apply _
  apply SchwartzMap.ext
  intro x
  rw [translateTest_apply]
  conv_rhs => rw [← he]
  rw [ft_value,ft_value,neg_sub,sub_eq_neg_add]
  apply integral_congr_ae
  filter_upwards with p
  change mode (-x) p * (mode a p * g p) = mode (-x+a) p * g p
  rw [← mul_assoc]
  simp only [mode,inner_add_left,mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]

lemma translate_continuous_flat (f : SchwartzMap H ℂ) :
    Continuous (fun a => translateTest a f) := by
  simp_rw [← slide]
  exact ft.continuous.comp (Modulation.shift_continuous
    (K := waves (.refl ℝ H)) (waves_re _) (ft.symm f))

def smoothFlat (f g : SchwartzMap H ℂ) :=
  ft (Modulation.summable (K := waves (.refl ℝ H)) (waves_re _) f (ft.symm g) volume).test

private lemma smoothFlat_apply (T : SchwartzMap H ℂ →L[ℂ] ℂ) (f g : SchwartzMap H ℂ) :
    T (smoothFlat f g) = ∫ a, f a * T (translateTest a g) := by
  let I := Modulation.summable (K := waves (.refl ℝ H)) (waves_re _) f (ft.symm g) volume
  change (T.comp ft.toContinuousLinearMap) I.test = _
  rw [SchwartzIntegral.interchange]
  apply integral_congr_ae
  filter_upwards with a
  rw [_root_.map_smul,smul_eq_mul,← slide]
  rfl

end FlatShift

def flatTests (n : ℕ) := changeVariables (flatten n).symm

lemma flat_translate (x : Positions n) (G : JointTest n) :
    (flatTests n).symm (translateTest (flatten n x) (flatTests n G)) =
      translateTest x G := by
  apply SchwartzMap.ext
  intro y
  change G ((flatten n).symm (flatten n y - flatten n x)) = G (y-x)
  rw [← map_sub,ContinuousLinearEquiv.symm_apply_apply]

theorem translate_continuous (G : JointTest n) :
    Continuous (fun a => translateTest a G) := by
  have hc := (flatTests n).symm.continuous.comp
    ((translate_continuous_flat (flatTests n G)).comp (flatten n).continuous)
  simpa only [comp_def,flat_translate] using! hc

def smooth (F G : JointTest n) : JointTest n :=
  (flatTests n).symm (smoothFlat (flatTests n F) (flatTests n G))

lemma smooth_apply (T : JointTest n →L[ℂ] ℂ) (F G : JointTest n) :
    T (smooth F G) = ∫ x, F x * T (translateTest x G) := by
  change (T.comp (flatTests n).symm.toContinuousLinearMap)
    (smoothFlat (flatTests n F) (flatTests n G)) = _
  rw [smoothFlat_apply,← (flatten_volume n).integral_comp (flatten n).toHomeomorph.measurableEmbedding]
  apply integral_congr_ae
  filter_upwards with x
  change F ((flatten n).symm (flatten n x)) *
    T ((flatTests n).symm (translateTest (flatten n x) (flatTests n G))) = _
  rw [flat_translate,ContinuousLinearEquiv.symm_apply_apply]

lemma smooth_comm (F G : JointTest n) : smooth F G = smooth G F := by
  apply SchwartzMap.ext
  intro y
  let δ : JointTest n →L[ℂ] ℂ := TensorWightman.pointEvaluation y
  let : (volume : Measure (Positions n)).Regular :=
    Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  let : (volume : Measure (Positions n)).IsNegInvariant :=
    Measure.IsAddHaarMeasure.isNegInvariant_of_regular _
  change δ (smooth F G) = δ (smooth G F)
  rw [smooth_apply,smooth_apply,← integral_sub_left_eq_self _ volume y]
  apply integral_congr_ae
  filter_upwards with x
  change F (y-x) * G (y-(y-x)) = G x * F (y-x)
  rw [sub_sub_cancel,mul_comm]

/-- The approximate identity is a tensor product of compact smooth
one-event tests at every arity, including the empty product. -/
lemma mollifier_limit (T : JointTest n →L[ℂ] ℂ) (F : JointTest n) :
    Tendsto (fun k => T (smooth (Multi.productTest 0 k) F)) atTop (𝓝 (T F)) := by
  have hc : Continuous (fun x => T (translateTest x F)) :=
    T.continuous.comp (translate_continuous F)
  have h0 : translateTest 0 F = F :=
    SchwartzMap.ext fun y => congrArg F (sub_zero y)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he := Metric.continuousAt_iff.mp (hc.continuousAt (x := 0)) (ε / 2) (half_pos hε)
  obtain ⟨δ,hδ,hd⟩ := he
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ)] with k hk
  rw [smooth_apply]
  refine lt_of_le_of_lt (Multi.average_close 0 k hc ?_) (half_lt_self hε)
  intro x hx
  simpa only [h0] using! hd ((Multi.weight_small hx).trans_lt hk)

end TensorWightman.QFT.JointVacuum
