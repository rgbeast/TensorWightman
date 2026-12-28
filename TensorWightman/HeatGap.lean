module

public import TensorWightman.Heat

@[expose] public section

/-!
# Sharp energy bounds from a single imaginary time

For any positive time step, either the quadratic form or the operator
norm bound on the vacuum complement detects exactly the empty open
energy band. Neither compactness nor a first positive eigenvalue is required.
-/

noncomputable section
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate

namespace TensorWightman.QFT.Last.Data
open Profile

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (d : Data E) {s b : ℝ}

def UpperHeat (s b : ℝ) : Prop :=
  ∀ u, ⟪d.o.Ω,u⟫_ℂ = 0 →
    (⟪u,d.heat s u⟫_ℂ).re ≤ Real.exp (-(s*b)) * ‖u‖^2

theorem upper_of_gap (hs : 0 ≤ s) (he : d.J.projection {p | p 3 ∈ Ioo 0 b} = 0) :
    d.UpperHeat s b := by
  intro u hu
  have hx : band timeAxis b = {p | p 3 ∈ Ioo 0 b} := by
    ext p
    simp only [band,mem_ofPred_eq,frequency_time,Complex.ofReal_re]
  rw [← hx] at he
  rw [d.heat_real hs,← d.integral_scalar]
  apply integral_mono_ae (d.heat_integrable hs u) (integrable_const _)
  filter_upwards [d.ae_lower time_timelike he hu] with p hp
  rw [frequency_time,Complex.ofReal_re] at hp
  exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hp hs))

theorem gap_of_upper (hs : 0 < s) (he : d.UpperHeat s b) :
    d.J.projection {p | p 3 ∈ Ioo 0 b} = 0 := by
  apply ContinuousLinearMap.ext
  intro w
  let S := {p : H4 | p 3 ∈ Ioo 0 b}
  have hm : MeasurableSet S :=
    (isOpen_Ioo.preimage (show Continuous (fun p : H4 => p 3) by fun_prop)).measurableSet
  let u := d.J.projection S w
  have ha : ∀ᵐ p ∂d.J.diagonal u, p ∈ S := d.ae_projection hm w
  have hu : ⟪d.o.Ω,u⟫_ℂ = 0 := by
    apply (d.ae_excited _).mp
    filter_upwards [ha] with p hp
    rintro rfl
    exact lt_irrefl (0 : ℝ) hp.1
  have hl := he u hu
  rw [d.heat_real hs.le,← d.integral_scalar] at hl
  have hn : ∀ᵐ p ∂d.J.diagonal u, 0 < Real.exp (-(s*p 3)) - Real.exp (-(s*b)) :=
    ha.mono fun _ hp => sub_pos.mpr (Real.exp_lt_exp.mpr
      (neg_lt_neg (mul_lt_mul_of_pos_left hp.2 hs)))
  have ha' : (0 : H4 → ℝ) ≤ᵐ[d.J.diagonal u]
      (fun p => Real.exp (-(s*p 3)) - Real.exp (-(s*b))) := hn.mono fun _ hp => hp.le
  have hi := (d.heat_integrable hs.le u).sub (integrable_const (Real.exp (-(s*b))))
  have hz : (∫ p, Real.exp (-(s*p 3)) - Real.exp (-(s*b)) ∂d.J.diagonal u) = 0 := by
    refine le_antisymm ?_ (integral_nonneg_of_ae ha')
    rw [integral_sub (d.heat_integrable hs.le u) (integrable_const _)]
    exact sub_nonpos.mpr hl
  have hh := (integral_eq_zero_iff_of_nonneg_ae ha' hi).mp hz
  apply d.zero_of_ae_false (u := u)
  filter_upwards [hn,hh] with p hp hp'
  exact hp.ne' hp'

theorem heat_gap_iff (hs : 0 < s) (b : ℝ) :
    d.J.projection {p | p 3 ∈ Ioo 0 b} = 0 ↔ d.UpperHeat s b :=
  ⟨d.upper_of_gap hs.le,d.gap_of_upper hs⟩

theorem heat_square (hs : 0 ≤ s) (u : E) :
    (⟪u,d.heat (s+s) u⟫_ℂ).re = ‖d.heat s u‖^2 := by
  rw [d.heat_add hs hs,← d.heat_symmetric,inner_self_eq_norm_sq_to_K]
  norm_cast

theorem norm_gap_iff (hs : 0 < s) (b : ℝ) :
    d.J.projection {p | p 3 ∈ Ioo 0 b} = 0 ↔
    ∀ u, ⟪d.o.Ω,u⟫_ℂ = 0 → ‖d.heat s u‖ ≤ Real.exp (-(s*b)) * ‖u‖ := by
  rw [d.heat_gap_iff (add_pos hs hs),UpperHeat]
  refine forall_congr' fun u => imp_congr_right fun _ => ?_
  rw [d.heat_square hs.le,add_mul,neg_add,Real.exp_add,← sq,← mul_pow]
  rw [sq_le_sq,abs_of_nonneg (norm_nonneg _),
    abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))]

theorem centered_iff (s b : ℝ) : d.UpperHeat s b ↔
    ∀ u, (⟪d.o.Q u,d.heat s (d.o.Q u)⟫_ℂ).re ≤ Real.exp (-(s*b)) * ‖d.o.Q u‖^2 := by
  refine ⟨fun he u => he _ (d.o.orthogonal u),fun he u hu => ?_⟩
  have hq : d.o.Q u = u := by
    change u - d.o.P u = u
    rw [d.o.project,hu,zero_smul,sub_zero]
  simpa only [hq] using! he u

theorem heat_centered (s : ℝ) (u v : E) :
    ⟪d.o.Q u,d.heat s (d.o.Q v)⟫_ℂ =
      ⟪u,d.heat s v⟫_ℂ - conj ⟪d.o.Ω,u⟫_ℂ * ⟪d.o.Ω,v⟫_ℂ := by
  have ho : ⟪d.o.Ω,d.heat s (d.o.Q v)⟫_ℂ = 0 := by
    rw [← d.heat_symmetric,d.heat_vacuum,d.o.orthogonal]
  calc
    _ = ⟪u,d.heat s (d.o.Q v)⟫_ℂ := by
      change ⟪u - d.o.P u,_⟫_ℂ = _
      rw [inner_sub_left,d.o.project,inner_smul_left,ho,mul_zero,sub_zero]
    _ = _ := by
      change ⟪u,d.heat s (v - d.o.P v)⟫_ℂ = _
      rw [map_sub,inner_sub_right,d.o.project,_root_.map_smul,d.heat_vacuum,
        inner_smul_right,inner_conj_symm,mul_comm]

end TensorWightman.QFT.Last.Data
