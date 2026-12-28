module

public import TensorWightman.FlatSupport

@[expose] public section

open scoped ContDiff

/-!
# A scaled cutoff for damped exponentials

The radius is reciprocal to one plus the norm of the frequency form.
This keeps the exponential uniformly bounded on the added collar.
Every Schwartz seminorm therefore costs only a power of the frequency
and a power of the reciprocal damping margin.
-/

noncomputable section
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.Residual
open Carriers SchwartzIntegral

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
    {A : Set P} {L : Form P} {c : ℝ}

def radial (A : Set P) (L : Form P) (x : P) : ℂ :=
  maskNear A (1 + ‖L‖) x • Complex.exp (L x)

lemma radial_smooth (A : Set P) (L : Form P) : ContDiff ℝ ∞ (radial A L) :=
  (mask_smooth _ _).smul L.contDiff.cexp

lemma Damped.near (hd : Damped A c L) (hc : 0 < c) (hc' : c ≤ 1) {x : P}
    (hx : x ∈ tsupport (maskNear A (1 + ‖L‖))) :
    c * ‖x‖ + (L x).re ≤ 1 := by
  obtain ⟨a,ha,he⟩ := mask_close (by positivity : 0 < 1 + ‖L‖) hx
  rw [dist_eq_norm,← one_div,le_div_iff₀ (by positivity : 0 < 1 + ‖L‖)] at he
  have hb := (Complex.re_le_norm (L (x-a))).trans (L.le_opNorm _)
  rw [map_sub,Complex.sub_re] at hb
  nlinarith only [hd a ha,hb,he,mul_le_mul_of_nonneg_left (norm_sub_norm_le x a) hc.le,
    mul_le_mul_of_nonneg_right hc' (norm_nonneg (x-a))]

lemma exp_weight {s t : ℝ} (hs : 0 ≤ s) (h : s + t ≤ 1) (k : ℕ) :
    s^k * Real.exp t ≤ (k.factorial:ℝ) * Real.exp 1 := by
  have hp : 0 < (k.factorial : ℝ) := by positivity
  have hh := (div_le_iff₀ hp).mp (Real.pow_div_factorial_le_exp s hs k)
  calc
    _ ≤ (Real.exp s * k.factorial) * Real.exp t :=
      mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le
    _ = (k.factorial:ℝ) * Real.exp (s+t) := by rw [Real.exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h) hp.le

lemma Damped.radial_weight (hd : Damped A c L) (hc : 0 < c) (hc' : c ≤ 1) {x : P}
    (hx : x ∈ tsupport (maskNear A (1 + ‖L‖))) (k : ℕ) :
    ‖x‖^k * ‖Complex.exp (L x)‖ ≤ (k.factorial:ℝ) * Real.exp 1 * (c⁻¹)^k := by
  have he := exp_weight (mul_nonneg hc.le (norm_nonneg x)) (hd.near hc hc' hx) k
  rw [mul_pow,mul_assoc] at he
  rw [Complex.norm_exp,inv_pow,← div_eq_mul_inv,
    le_div_iff₀ (by positivity : 0 < c^k),mul_comm]
  exact he

private lemma power_bound {x r s c a b t : ℝ} {k i j : ℕ} (hi : i ≤ j)
    (hr : 0 ≤ r) (hc : 0 < c)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (he : x^k * s ≤ b * (c⁻¹)^k) :
    x^k * (t * (a * r^i) * (s * r^(j-i))) ≤ t * a * b * (r + c⁻¹)^(k+j) := by
  calc
    _ = t * a * (x^k * s) * r^j := by
      rw [show r^j = r^i * r^(j-i) by rw [← pow_add,Nat.add_sub_of_le hi]]
      ring
    _ ≤ t * a * (b * (c⁻¹)^k) * r^j :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity)) (by positivity)
    _ = t * a * b * ((c⁻¹)^k * r^j) := by ring
    _ ≤ _ := by
      rw [pow_add]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left hr) _)
        (pow_le_pow_left₀ hr (le_add_of_nonneg_right (by positivity)) _) (by positivity) (by positivity)

set_option maxHeartbeats 800000 in
theorem radial_jet (A : Set P) (k j : ℕ) : ∃ B : ℝ, 0 ≤ B ∧
    ∀ (c : ℝ), 0 < c → c ≤ 1 → ∀ L : Form P, Damped A c L → ∀ x : P,
      ‖x‖^k * ‖iteratedFDeriv ℝ j (radial A L) x‖ ≤ B * (1 + ‖L‖ + c⁻¹)^(k+j) := by
  choose D hD he using mask_jet (P := P)
  let b := (k.factorial:ℝ) * Real.exp 1
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  let B := ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) * D i * b
  have hB : 0 ≤ B :=
    Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (by positivity) (hD i)) hb
  refine ⟨B,hB,fun c hc hc' L hd x => ?_⟩
  let r := 1 + ‖L‖
  have hr : 0 ≤ r := by dsimp only [r]; positivity
  by_cases hm : x ∈ tsupport (maskNear A r)
  · apply (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_smul_le
      (mask_smooth A r) L.contDiff.cexp x (n := j) (mod_cast le_top)) (by positivity)).trans
    dsimp only [B]
    rw [Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    have hp : ‖L‖ ≤ r := le_add_of_nonneg_left zero_le_one
    have hu := (exp_jet L x (j-i)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hp (j-i)) (norm_nonneg _))
    apply (mul_le_mul_of_nonneg_left (mul_le_mul
      (mul_le_mul_of_nonneg_left (he i A r hr x) (by positivity)) hu
      (norm_nonneg _) (mul_nonneg (by positivity) (mul_nonneg (hD i) (by positivity))))
      (by positivity)).trans
    exact power_bound (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hr hc (hD i) hb (by positivity) (hd.radial_weight hc hc' hm k)
  have hz : iteratedFDeriv ℝ j (radial A L) x = 0 := by
    by_contra hn
    apply (notMem_tsupport_iff_eventuallyEq.mpr
      (show radial A L =ᶠ[𝓝 x] (fun _ => 0) from ?_)) (support_iteratedFDeriv_subset j hn)
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hm] with y hy
    change maskNear A r y = 0 at hy
    change maskNear A r y • Complex.exp (L y) = 0
    rw [hy,zero_smul]
  rw [hz,norm_zero,mul_zero]
  exact mul_nonneg hB (by positivity)

def scaledPacket (hc : 0 < c) (hc' : c ≤ 1) (hd : Damped A c L) : SchwartzMap P ℂ where
  toFun := radial A L
  smooth' := radial_smooth A L
  decay' k j := by
    obtain ⟨B,_,hb⟩ := radial_jet A k j
    exact ⟨_,hb c hc hc' L hd⟩

theorem scaled_bound (A : Set P) (k j : ℕ) : ∃ B : ℝ, 0 ≤ B ∧
    ∀ (c : ℝ) (hc : 0 < c) (hc' : c ≤ 1) (L : Form P) (hd : Damped A c L),
      sn k j (scaledPacket hc hc' hd) ≤ B * (1 + ‖L‖ + c⁻¹)^(k+j) := by
  obtain ⟨B,hB,hb⟩ := radial_jet A k j
  exact ⟨B,hB,fun c hc hc' L hd => SchwartzMap.seminorm_le_bound ℂ k j _
    (mul_nonneg hB (by positivity)) (hb c hc hc' L hd)⟩

theorem scaled_germ (hc : 0 < c) (hc' : c ≤ 1) (hd : Damped A c L) {x : P} (hx : x ∈ A) :
    ⇑(scaledPacket hc hc' hd) =ᶠ[𝓝 x] ⇑(packet A L) := by
  refine EventuallyEq.trans ?_ (packet_near ⟨c,hc,hd⟩ hx).symm
  filter_upwards [mask_one (1+‖L‖) hx] with y hy
  change maskNear A (1+‖L‖) y • Complex.exp (L y) = _
  rw [hy,one_smul]

end TensorWightman.Residual
