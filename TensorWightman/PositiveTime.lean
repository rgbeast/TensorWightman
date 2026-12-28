module

public import TensorWightman.HeatGenerator

@[expose] public section

/-!
# Positive physical time translations

No spectrum condition is assumed in this file. Positivity of the
quadratic form on the strong derivative graph rules out every bounded
negative energy window. Conversely nonnegative spectral support gives
positive energy on the full domain of the time generator.
-/

noncomputable section
open Function Set Filter Topology MeasureTheory
open scoped Real InnerProductSpace ComplexConjugate ENNReal

namespace TensorWightman.QFT
open Profile

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def Action.PositiveTime (A : Action E) : Prop :=
  ∀ u y, HasDerivAt (fun t : ℝ => A.T (t,0) u) (Complex.I • y) 0 → 0 ≤ (⟪u,y⟫_ℂ).re

namespace PVM.Family
variable {P : PVM E} (F : Family P) {A : Action E}

def energyForm (v w : E) (x : F.X) := (⟪F.ψ v x,F.ψ w x⟫_ℂ).re

lemma energy_integrable (v w : E) : Integrable (F.energyForm v w) F.measure :=
  (L2.integrable_inner (𝕜 := ℂ) (F.U v) (F.U w)).re

lemma energy_integral (v w : E) :
    ∫ z, F.energyForm v w z ∂F.measure = (⟪v,w⟫_ℂ).re := by
  rw [F.pair]
  exact integral_re (L2.integrable_inner (𝕜 := ℂ) (F.U v) (F.U w))

lemma energy_value {v w : E} {x : F.X} (h : F.ψ w x = (F.energy x : ℂ) * F.ψ v x) :
    F.energyForm v w x = F.energy x * ‖F.ψ v x‖^2 := by
  unfold energyForm
  rw [h,← smul_eq_mul,inner_smul_right,inner_self_eq_norm_sq_to_K]
  change ((F.energy x : ℂ) * (↑‖F.ψ v x‖ : ℂ)^2).re = _
  rw [← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re]

lemma positive_of_supported (hc : A.Represents P.μ)
    (he : ∀ᵐ x ∂F.measure, 0 ≤ F.energy x) : A.PositiveTime := by
  intro u y hy
  rw [← F.energy_integral]
  apply integral_nonneg_of_ae
  filter_upwards [he,(Last.Data.time_derivative F hc u y).mp hy] with x hx h
  rw [F.energy_value h]
  exact mul_nonneg hx (sq_nonneg _)

def negativeInterval (a : ℝ) := {q : Four | q.1 ∈ Ioo a 0}

lemma negative_open (a : ℝ) : IsOpen (negativeInterval a) :=
  isOpen_Ioo.preimage continuous_fst

def clip (a : ℝ) (q : Four) := max a (min q.1 0)

lemma clip_norm {a : ℝ} (ha : a < 0) (q : Four) : ‖(clip a q : ℂ)‖ ≤ -a := by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos
    (show clip a q ≤ 0 from max_le ha.le (min_le_right _ _)),neg_le_neg_iff]
  exact le_max_left _ _

include F in
theorem negative_zero (hc : A.Represents P.μ) (hp : A.PositiveTime)
    {a : ℝ} (ha : a < 0) : P.P (negativeInterval a) = 0 := by
  apply ContinuousLinearMap.ext
  intro u
  let v := P.P (negativeInterval a) u
  have hm : Continuous (fun q => (clip a q : ℂ)) := by unfold clip; fun_prop
  obtain ⟨T,hT⟩ := F.exists_mult (fun x => (clip a (F.momentum x) : ℂ))
    (hm.measurable.comp F.measurable) (C := -a) (fun x => clip_norm ha _)
  have hs : ∀ᵐ x ∂F.measure, F.ψ v x ≠ 0 → F.energy x ∈ Ioo a 0 := by
    filter_upwards [F.projection (negative_open a).measurableSet u] with x hx
    intro hn
    by_contra he
    apply hn
    exact hx.trans (indicator_of_notMem (show x ∉ F.momentum ⁻¹' negativeInterval a from he) _)
  have he : ∀ᵐ x ∂F.measure, F.ψ (T v) x = (F.energy x : ℂ) * F.ψ v x := by
    filter_upwards [hs,hT v] with x hx ht
    rw [ht]
    by_cases hz : F.ψ v x = 0
    · rw [hz,mul_zero,mul_zero]
    change (↑(max a (min (F.energy x) 0)) : ℂ) * _ = _
    rw [min_eq_left (hx hz).2.le,max_eq_right (hx hz).1.le]
  have hd := hp v (T v) ((Last.Data.time_derivative F hc _ _).mpr he)
  have hl : ∀ᵐ x ∂F.measure, F.ψ v x ≠ 0 → F.energyForm v (T v) x < 0 := by
    filter_upwards [hs,he] with x hx ht
    intro hn
    rw [F.energy_value ht]
    exact mul_neg_of_neg_of_pos (hx hn).2 (sq_pos_of_pos (norm_pos_iff.mpr hn))
  have hn : 0 ≤ᵐ[F.measure] fun x => -F.energyForm v (T v) x := by
    filter_upwards [hl] with x hx
    by_cases hz : F.ψ v x = 0
    · simp [energyForm,hz]
    exact neg_nonneg.mpr (hx hz).le
  have hz : (∫ x, -F.energyForm v (T v) x ∂F.measure) = 0 := by
    refine le_antisymm ?_ (integral_nonneg_of_ae hn)
    rw [integral_neg,F.energy_integral]
    exact neg_nonpos.mpr hd
  have hh := (integral_eq_zero_iff_of_nonneg_ae hn (F.energy_integrable v (T v)).neg).mp hz
  change v = 0
  rw [← norm_eq_zero,← sq_eq_zero_iff,← F.norm]
  apply integral_eq_zero_of_ae
  filter_upwards [hh,hl] with x hx h
  have he' : F.ψ v x = 0 := by
    by_contra hc'
    exact (neg_pos.mpr (h hc')).ne' hx
  simp [he']

end PVM.Family
end TensorWightman.QFT
