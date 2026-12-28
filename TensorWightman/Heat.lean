module

public import TensorWightman.Rayleigh

@[expose] public section

/-!
# Imaginary time translations without a stress field

The nonnegative-time heat operators are constructed directly from the
spectral resolution of the translation representation. Their diagonal
coefficients are Laplace transforms of the original spectral measures.
Clipping the parameters makes the multiplier bounded on the ambient
space. It has no effect on nonnegative times and future momenta.
-/

noncomputable section
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate

namespace TensorWightman.QFT
open Profile Tube

namespace PVM.Family
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {P : PVM E} (F : Family P)

theorem equal {u v : E} (h : ∀ᵐ z ∂F.measure, F.ψ u z = F.ψ v z) : u = v :=
  F.U.injective (Lp.ext h)

theorem multiplier_diagonal (g : Four → ℂ) (hg : Continuous g) (u v : E)
    (h : ∀ᵐ z ∂F.measure, F.ψ v z = g (F.momentum z) * F.ψ u z) :
    ⟪u,v⟫_ℂ = ∫ p, g p ∂P.μ u := by
  rw [← F.law,integral_map F.measurable.aemeasurable hg.aestronglyMeasurable,F.pair]
  have hd := integral_withDensity_eq_integral_smul₀ (F.square u).aemeasurable.real_toNNReal
    (fun x => g (F.momentum x))
  symm
  apply hd.trans
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [hx,← smul_eq_mul,inner_smul_right,inner_self_eq_norm_sq_to_K,
    NNReal.smul_def,Real.coe_toNNReal _ (sq_nonneg _),← Complex.coe_smul,smul_eq_mul]
  change (↑(‖F.ψ u x‖^2) : ℂ) * _ = _ * (↑‖F.ψ u x‖ : ℂ)^2
  rw [Complex.ofReal_pow,mul_comm]

end PVM.Family

namespace Last.Data
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (d : Data E) {s t : ℝ}

def damping (s e : ℝ) := Real.exp (-(max s 0 * max 0 e))

theorem damping_continuous : Continuous (fun p : ℝ × ℝ => damping p.1 p.2) := by
  unfold damping
  fun_prop

lemma damping_norm (s e : ℝ) : ‖(damping s e : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real,Real.norm_eq_abs,damping,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
  exact neg_nonpos.mpr (mul_nonneg (le_max_right _ _) (le_max_left _ _))

theorem factor_continuous (s : ℝ) : Continuous (fun q : Four => (damping s q.1 : ℂ)) := by
  unfold damping
  fun_prop

def diagonal := Null.F d.spectral

lemma heat_exists (s : ℝ) :
    ∃ H : E →L[ℂ] E, ∀ u, ∀ᵐ z ∂d.diagonal.measure,
      d.diagonal.ψ (H u) z = (damping s (d.diagonal.energy z) : ℂ) * d.diagonal.ψ u z :=
  d.diagonal.exists_mult (fun z => (damping s (d.diagonal.energy z) : ℂ))
    ((factor_continuous s).measurable.comp d.diagonal.measurable)
    (C := 1) (fun z => damping_norm s (d.diagonal.energy z))

def heat (s : ℝ) : E →L[ℂ] E := (d.heat_exists s).choose

theorem heat_eval (s : ℝ) (u : E) : ∀ᵐ z ∂d.diagonal.measure,
    d.diagonal.ψ (d.heat s u) z = (damping s (d.diagonal.energy z) : ℂ) * d.diagonal.ψ u z :=
  (d.heat_exists s).choose_spec u

theorem heat_identity (u : E) : d.heat 0 u = u := by
  apply d.diagonal.equal
  filter_upwards [d.heat_eval 0 u] with z hz
  simpa [damping] using! hz

theorem heat_add (hs : 0 ≤ s) (ht : 0 ≤ t) (u : E) :
    d.heat (s+t) u = d.heat s (d.heat t u) := by
  apply d.diagonal.equal
  filter_upwards [d.heat_eval (s+t) u,d.heat_eval s (d.heat t u),d.heat_eval t u] with z hz ha hb
  rw [hz,ha,hb,damping,damping,damping,max_eq_left hs,max_eq_left ht,
    max_eq_left (add_nonneg hs ht),add_mul,neg_add,Real.exp_add,Complex.ofReal_mul,mul_assoc]

theorem heat_norm (s : ℝ) (u : E) : ‖d.heat s u‖ ≤ ‖u‖ := by
  rw [← d.diagonal.U.norm_map (d.heat s u),← d.diagonal.U.norm_map u]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [d.heat_eval s u] with z hz
  change ‖d.diagonal.ψ (d.heat s u) z‖ ≤ ‖d.diagonal.ψ u z‖
  rw [hz,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (damping_norm _ _)

theorem heat_symmetric (s : ℝ) (u v : E) :
    ⟪d.heat s u,v⟫_ℂ = ⟪u,d.heat s v⟫_ℂ := by
  rw [d.diagonal.pair,d.diagonal.pair u]
  apply integral_congr_ae
  filter_upwards [d.heat_eval s u,d.heat_eval s v] with z hu hv
  simp only [hu,hv,RCLike.inner_apply,map_mul,Complex.conj_ofReal]
  ring

theorem heat_vacuum (s : ℝ) : d.heat s d.o.Ω = d.o.Ω := by
  apply d.diagonal.equal
  filter_upwards [d.heat_eval s d.o.Ω,Wightman.System.vacuum_zero d.spectral] with z h hz
  rw [h]
  by_cases hp : d.diagonal.momentum z = 0
  · have he : d.diagonal.energy z = 0 := congrArg Prod.fst hp
    simp [he,damping]
  · have he : d.diagonal.ψ d.o.Ω z = 0 := hz hp
    rw [he,mul_zero]

theorem heat_laplace (hs : 0 ≤ s) (u : E) :
    ⟪u,d.heat s u⟫_ℂ = ↑(∫ p, Real.exp (-(s*p 3)) ∂d.J.diagonal u) := by
  let g (q : Four) : ℂ := damping s q.1
  have hg : Continuous g := factor_continuous s
  rw [d.diagonal.multiplier_diagonal g hg u _ (d.heat_eval s u)]
  change (∫ p, g p ∂(d.J.diagonal u).map mom) = _
  rw [integral_map mom.continuous.measurable.aemeasurable hg.aestronglyMeasurable]
  refine Eq.trans ?_ (integral_ofReal (𝕜 := ℂ) (μ := d.J.diagonal u)
    (f := fun p => Real.exp (-(s*p 3))))
  apply integral_congr_ae
  filter_upwards [d.ae_future u] with p hp
  have hn : 0 ≤ p 3 := (norm_nonneg _).trans hp
  change (damping s (p 3) : ℂ) = _
  rw [damping,max_eq_left hs,max_eq_right hn]
  rfl

theorem heat_real (hs : 0 ≤ s) (u : E) :
    (⟪u,d.heat s u⟫_ℂ).re = ∫ p, Real.exp (-(s*p 3)) ∂d.J.diagonal u := by
  rw [d.heat_laplace hs,Complex.ofReal_re]

theorem heat_integrable (hs : 0 ≤ s) (u : E) :
    Integrable (fun p => Real.exp (-(s*p 3))) (d.J.diagonal u) := by
  have hc : Continuous (fun p : H4 => Real.exp (-(s*p 3))) := by fun_prop
  apply Integrable.mono' (integrable_const (1 : ℝ)) hc.aestronglyMeasurable
  filter_upwards [d.ae_future u] with p hp
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
  exact neg_nonpos.mpr (mul_nonneg hs ((norm_nonneg _).trans hp))

end Last.Data
end TensorWightman.QFT
