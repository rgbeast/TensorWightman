module

public import TensorWightman.UniformSchwartz

@[expose] public section

/-!
# Polynomial densities and Schwartz moments

Quantitative pairing bounds for continuous densities of polynomial
growth. The estimate uses one finite set of Schwartz seminorms for
every density of a fixed growth order.
-/

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Real

namespace TensorWightman.QFT.Schwartz

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

def weighted (n : ℕ) (f : S X) (x : X) : ℝ := (1 + ‖x‖)^n * ‖f x‖

lemma weighted_nonneg (n : ℕ) (f : S X) (x : X) : 0 ≤ weighted n f x := by
  unfold weighted
  positivity

lemma weighted_decay (n k : ℕ) (f : S X) (x : X) :
    weighted n f x ≤ (1 + ‖x‖)^(-(k:ℝ)) *
      (2^(k+n) * ((Finset.Iic (k+n,0)).sup (schwartzSeminormFamily ℂ X ℂ)) f) := by
  rw [Real.rpow_neg (by positivity),← div_eq_inv_mul,le_div_iff₀' (by positivity),
    Real.rpow_natCast,weighted,← mul_assoc,← pow_add]
  have he := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (k+n,0))
    (k := k+n) (n := 0) le_rfl le_rfl f x
  rw [norm_iteratedFDeriv_zero] at he
  exact he

variable {g : X → ℂ} {N : ℕ} {C : ℝ}

lemma weighted_majorant (hb : ∀ x, ‖g x‖ ≤ C * (1 + ‖x‖)^N) (f : S X) (x : X) :
    ‖g x * f x‖ ≤ C * weighted N f x := by
  rw [norm_mul,weighted,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)

variable [MeasurableSpace X] [BorelSpace X]

theorem weighted_bound (μ : Measure X) [hμ : μ.HasTemperateGrowth] (n : ℕ) :
    ∃ s : Finset (ℕ × ℕ), ∃ B : ℝ, 0 ≤ B ∧ ∀ f : S X, Integrable (weighted n f) μ ∧
      (∫ x, weighted n f x ∂μ) ≤ B * (s.sup (schwartzSeminormFamily ℂ X ℂ)) f := by
  obtain ⟨k,hk⟩ := hμ.exists_integrable
  let s := Finset.Iic (k+n,0)
  refine ⟨s,(∫ x : X, (1 + ‖x‖)^(-(k:ℝ)) ∂μ) * 2^(k+n),by positivity,fun f => ?_⟩
  let b := (s.sup (schwartzSeminormFamily ℂ X ℂ)) f
  have hi := hk.mul_const (2^(k+n) * b)
  have hc : Continuous (weighted n f) := by unfold weighted; fun_prop
  have hf : Integrable (weighted n f) μ := hi.mono' hc.aestronglyMeasurable <|
    ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (weighted_nonneg n f x)]
      exact weighted_decay n k f x
  refine ⟨hf,(integral_mono hf hi (weighted_decay n k f)).trans ?_⟩
  rw [integral_mul_const,mul_assoc]

theorem weighted_integrable (μ : Measure X) [μ.HasTemperateGrowth] (n : ℕ) (f : S X) :
    Integrable (weighted n f) μ := by
  obtain ⟨_,_,_,h⟩ := weighted_bound μ n
  exact (h f).1

theorem polynomial_integrable (μ : Measure X) [μ.HasTemperateGrowth]
    (hc : Continuous g) (hb : ∀ x, ‖g x‖ ≤ C * (1 + ‖x‖)^N) (f : S X) :
    Integrable (fun x => g x * f x) μ :=
  ((weighted_integrable μ N f).const_mul C).mono' (hc.mul f.continuous).aestronglyMeasurable
    (ae_of_all _ (weighted_majorant hb f))

theorem polynomial_norm (μ : Measure X) [μ.HasTemperateGrowth]
    (hb : ∀ x, ‖g x‖ ≤ C * (1 + ‖x‖)^N) (f : S X) :
    ‖∫ x, g x * f x ∂μ‖ ≤ C * ∫ x, weighted N f x ∂μ := by
  rw [← integral_const_mul]
  exact norm_integral_le_of_norm_le ((weighted_integrable μ N f).const_mul C)
    (ae_of_all _ (weighted_majorant hb f))

def density (μ : Measure X) [μ.HasTemperateGrowth] (hc : Continuous g)
    (hC : 0 ≤ C) (hb : ∀ x, ‖g x‖ ≤ C * (1 + ‖x‖)^N) : S X →L[ℂ] ℂ :=
  SchwartzMap.mkCLMtoNormedSpace (fun f => ∫ x, g x * f x ∂μ)
    (fun f a => by
      simp only [add_apply,mul_add]
      exact integral_add (polynomial_integrable μ hc hb f) (polynomial_integrable μ hc hb a))
    (fun c f => by
      change (∫ x, g x * (c * f x) ∂μ) = c * ∫ x, g x * f x ∂μ
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun x => mul_left_comm _ _ _))
    (by
      obtain ⟨s,B,hB,h⟩ := weighted_bound μ N
      refine ⟨s,C*B,mul_nonneg hC hB,fun f => ?_⟩
      rw [mul_assoc]
      exact (polynomial_norm μ hb f).trans (mul_le_mul_of_nonneg_left (h f).2 hC))

end TensorWightman.QFT.Schwartz
