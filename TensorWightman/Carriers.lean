module

public import TensorWightman.Schwartz
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

@[expose] public section

open scoped ContDiff

/-! Schwartz cutoffs, damped tests, oscillatory integrals and carriers. -/
section
open Set Filter Topology MeasureTheory ContinuousLinearMap Metric
open scoped Convolution
namespace TensorWightman.Residual
noncomputable section

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
abbrev haarP (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P] : Measure P := (Module.finBasis ℝ P).addHaar
local instance regP : (haarP P).Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure (haarP P)
local instance negP : (haarP P).IsNegInvariant := Measure.IsAddHaarMeasure.isNegInvariant_of_regular (haarP P)

lemma conv_bound (n : ℕ) {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : U →L[ℝ] ℝ →L[ℝ] V) (f : P → U)
    (hc : HasCompactSupport f) (hf : ContDiff ℝ ∞ f) :
    ∃ B : ℝ, ∀ g : P → ℝ, LocallyIntegrable g (haarP P) → (∀ x, ‖g x‖ ≤ 1) → ∀ x, ‖iteratedFDeriv ℝ n (f ⋆[L, haarP P] g) x‖ ≤ B := by
  induction n generalizing U V with
  | zero =>
    have hi := (hf.continuous.integrable_of_hasCompactSupport (μ := haarP P) hc).norm.const_mul ‖L‖
    refine ⟨∫ y, ‖L‖ * ‖f y‖ ∂haarP P, fun g _ hb x => ?_⟩
    rw [norm_iteratedFDeriv_zero, convolution_def]
    apply norm_integral_le_of_norm_le hi
    filter_upwards with y
    exact (L.le_opNorm₂ _ _).trans (mul_le_of_le_one_right (by positivity) (hb _))
  | succ n ih =>
    obtain ⟨B,hB⟩ := ih (L.precompL P) (fderiv ℝ f)
      (hc.fderiv ℝ) (hf.fderiv_right (by simp))
    refine ⟨B,fun g hg hb x => ?_⟩
    have he : fderiv ℝ (f ⋆[L, haarP P] g) = (fderiv ℝ f ⋆[L.precompL P, haarP P] g) := by
      funext x
      exact (hc.hasFDerivAt_convolution_left L (hf.of_le (by simp)) hg x).fderiv
    rw [← norm_iteratedFDeriv_fderiv, he]
    exact hB g hg hb x

variable {τ m : ℝ}
def bumpP (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] (ht : 0 < τ) : ContDiffBump (0 : P) :=
  ⟨τ/16, τ/8, by positivity, by linarith⟩

def mask (S : Set P) (τ : ℝ) :=
  (thickening (τ/4) S).indicator (fun _ => (1:ℝ))

def cutoff (S : Set P) (ht : 0 < τ) :=
  ((bumpP P ht).normed (haarP P) ⋆[lsmul ℝ ℝ, haarP P] mask S τ)

lemma mask_local (S : Set P) (τ : ℝ) : LocallyIntegrable (mask S τ) (haarP P) :=
  (locallyIntegrable_const _).indicator isOpen_thickening.measurableSet

lemma cutoff_smooth (S : Set P) (ht : 0 < τ) : ContDiff ℝ ∞ (cutoff S ht) :=
  (bumpP P ht).hasCompactSupport_normed.contDiff_convolution_left _
    (bumpP P ht).contDiff_normed (mask_local S τ)

lemma cutoff_bounds (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P] (ht : 0 < τ) (n : ℕ) :
    ∃ B : ℝ, ∀ S : Set P, ∀ x, ‖iteratedFDeriv ℝ n (cutoff S ht) x‖ ≤ B := by
  obtain ⟨B,h⟩ := conv_bound n (lsmul ℝ ℝ) (bumpP P ht).hasCompactSupport_normed
    (bumpP P ht).contDiff_normed (P := P) (f := (bumpP P ht).normed (haarP P))
  refine ⟨B,fun S => h _ (mask_local S τ) ?_⟩
  intro x
  by_cases h : x ∈ thickening (τ/4) S <;> simp [mask,h]

lemma cutoff_one {S : Set P} (ht : 0 < τ) {x : P}
    (hx : x ∈ thickening (τ/8) S) : cutoff S ht x = 1 := by
  obtain ⟨z,hz,hd⟩ := mem_thickening_iff.mp hx
  have h : ∀ y ∈ ball x (bumpP P ht).rOut, mask S τ y = 1 := by
    intro y hy
    change dist y x < τ/8 at hy
    exact indicator_of_mem (mem_thickening_iff.mpr ⟨z,hz,by linarith [dist_triangle y x z]⟩) _
  have h0 := h x (mem_ball_self (show 0 < (bumpP P ht).rOut from by change 0 < τ/8; positivity))
  exact (ContDiffBump.normed_convolution_eq_right (μ := haarP P) (φ := bumpP P ht)
    (g := mask S τ) (fun y hy => (h y hy).trans h0.symm)).trans h0

lemma cutoff_support (S : Set P) (ht : 0 < τ) :
    tsupport (cutoff S ht) ⊆ thickening (τ/2) S := by
  intro x hx
  obtain ⟨b,hb,hd⟩ := Metric.mem_closure_iff.mp hx (τ/8) (by positivity)
  by_contra h
  have he : ∀ y ∈ ball b (bumpP P ht).rOut, mask S τ y = 0 := by
    intro y hy
    change dist y b < τ/8 at hy
    unfold mask
    apply indicator_of_notMem
    intro hm
    obtain ⟨z,hz,hd'⟩ := mem_thickening_iff.mp hm
    apply h
    exact mem_thickening_iff.mpr ⟨z,hz,by
      linarith [dist_triangle x b z,dist_triangle b y z,dist_comm y b]⟩
  have h0 := he b (mem_ball_self (show 0 < (bumpP P ht).rOut from by change 0 < τ/8; positivity))
  apply hb
  exact (ContDiffBump.normed_convolution_eq_right (μ := haarP P) (φ := bumpP P ht)
    (g := mask S τ) (fun y hy => (he y hy).trans h0.symm)).trans h0
lemma cutoff_jet_zero {S : Set P} (ht : 0 < τ) {x : P}
    (hx : x ∉ thickening (τ/2) S) (j : ℕ) :
    iteratedFDeriv ℝ j (cutoff S ht) x = 0 := by
  by_contra h
  exact hx (cutoff_support S ht (support_iteratedFDeriv_subset j h))

/-- Local bounds on derivatives suffice for all Schwartz seminorms. -/
lemma cutoff_product (ht : 0 < τ) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Set P) (g : P → ℂ), ContDiff ℝ ∞ g →
      ∀ (k : ℕ) (B : ℝ), 0 ≤ B →
      (∀ i ≤ j, ∀ x ∈ thickening (τ/2) S, ‖x‖^k * ‖iteratedFDeriv ℝ i g x‖ ≤ B) →
      ∀ x, ‖x‖^k * ‖iteratedFDeriv ℝ j (fun y => cutoff S ht y • g y) x‖ ≤ C*B := by
  choose A hA using cutoff_bounds P ht
  have ha (i : ℕ) : 0 ≤ A i := (norm_nonneg _).trans (hA i ∅ 0)
  refine ⟨∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) * A i,
    Finset.sum_nonneg (fun i _ => mul_nonneg (by positivity) (ha i)),?_⟩
  intro S g hg k B hB h x
  apply (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_smul_le (cutoff_smooth S ht)
    hg x (n := j) (mod_cast le_top)) (by positivity)).trans
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  by_cases hx : x ∈ thickening (τ/2) S
  · rw [mul_left_comm]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hA i S x) (by positivity))
      (h _ (Nat.sub_le _ _) x hx) (by positivity) (mul_nonneg (by positivity) (ha i))
  · rw [cutoff_jet_zero ht hx i,norm_zero,mul_zero,zero_mul,mul_zero]
    exact mul_nonneg (mul_nonneg (by positivity) (ha i)) hB

section Estimates
omit [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]

abbrev Form (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] := P →L[ℝ] ℂ

def Damped (A : Set P) (c : ℝ) (L : Form P) :=
  ∀ z ∈ A, (L z).re ≤ -(c * ‖z‖)

variable {A : Set P} {c B : ℝ} {L K : Form P}

lemma weight (hc : 0 < c) (hB : 0 ≤ B) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ L : Form P, ‖L‖ ≤ B → Damped A c L →
      ∀ z ∈ thickening ((1:ℝ)/2) A, ‖z‖^k * ‖Complex.exp (L z)‖ ≤ M := by
  obtain ⟨R,hR⟩ := eventually_atTop.mp (polynomial 1 k hc)
  refine ⟨(1 + (max R 0)^k) * Real.exp (B+c),by positivity,?_⟩
  intro L hL hd z hz
  obtain ⟨w,hw,hdist⟩ := mem_thickening_iff.mp hz
  rw [dist_eq_norm] at hdist
  have h1 := (L.le_opNorm (z-w)).trans
    (mul_le_mul hL (show ‖z-w‖ ≤ 1 by linarith) (norm_nonneg _) hB)
  have h2 : (L (z-w)).re ≤ B := (Complex.re_le_norm _).trans (by simpa using h1)
  rw [map_sub,Complex.sub_re] at h2
  have h3 : ‖z‖ ≤ ‖w‖ + 1 := by linarith [norm_sub_norm_le z w]
  have he : ‖z‖*c + (L z).re ≤ B+c := by
    nlinarith [hd w hw,mul_le_mul_of_nonneg_right h3 hc.le]
  have hp : ‖z‖^k ≤ (1 + (max R 0)^k) * Real.exp (‖z‖*c) := by
    rcases le_total R ‖z‖ with h|h
    · apply le_trans _ (le_mul_of_one_le_left (Real.exp_pos _).le (by simp))
      simpa using hR _ h
    · apply le_trans _ (le_mul_of_one_le_right (by positivity)
        (Real.one_le_exp_iff.mpr (by positivity)))
      exact (pow_le_pow_left₀ (norm_nonneg _) (h.trans (le_max_left R 0)) k).trans (le_add_of_nonneg_left zero_le_one)
  apply (mul_le_mul_of_nonneg_right hp (norm_nonneg _)).trans
  rw [mul_assoc,show ‖Complex.exp (L z)‖ = Real.exp (L z).re from Complex.norm_exp _,
    ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by positivity)

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F]

def signal (L : Form P) (a : F) (z : P) := Complex.exp (L z) • a

lemma jet_step (L : Form P) (a : F) (z : P) :
    HasFDerivAt (signal L a) (signal L (L.smulRight a) z) z := by
  convert (L.hasFDerivAt.cexp.smul_const a) using 1 <;> ext x <;> simp [signal,mul_smul]

lemma coeff (L : Form P) (a : F) : ‖L.smulRight a‖ ≤ ‖L‖ * ‖a‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  rw [smulRight_apply,norm_smul,mul_right_comm]
  exact mul_le_mul_of_nonneg_right (L.le_opNorm x) (norm_nonneg _)

lemma exp_diff (u v : ℂ) :
    ‖Complex.exp u - Complex.exp v‖ ≤
      2 * (‖Complex.exp u‖ + ‖Complex.exp v‖) * ‖u-v‖ := by
  by_cases h : ‖u-v‖ ≤ 1
  · have he : Complex.exp u - Complex.exp v = Complex.exp v * (Complex.exp (u-v) - 1) := by
      rw [mul_sub,← Complex.exp_add,add_sub_cancel,mul_one]
    rw [he,norm_mul]
    apply (mul_le_mul_of_nonneg_left (Complex.norm_exp_sub_one_le h)
      (norm_nonneg (Complex.exp v))).trans
    change ‖Complex.exp v‖ * (2 * ‖u-v‖) ≤ _
    nlinarith [mul_nonneg (norm_nonneg (Complex.exp u)) (norm_nonneg (u-v))]
  · apply (norm_sub_le _ _).trans
    apply le_trans _ (le_mul_of_one_le_right (by positivity) (le_of_not_ge h))
    linarith [norm_nonneg (Complex.exp u),norm_nonneg (Complex.exp v)]

lemma weighted_diff (hc : 0 < c) (hB : 0 ≤ B) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ L K : Form P, ‖L‖ ≤ B → ‖K‖ ≤ B →
      Damped A c L → Damped A c K → ∀ z ∈ thickening ((1:ℝ)/2) A,
      ‖z‖^k * ‖Complex.exp (L z) - Complex.exp (K z)‖ ≤ M * ‖L-K‖ := by
  obtain ⟨M,hM,h⟩ := weight (A := A) hc hB (k+1)
  refine ⟨4*M,by positivity,?_⟩
  intro L K hl hk dl dk z hz
  have ha := add_le_add (h L hl dl z hz) (h K hk dk z hz)
  rw [pow_succ] at ha
  apply (mul_le_mul_of_nonneg_left ((exp_diff (L z) (K z)).trans
    (mul_le_mul_of_nonneg_left ((L-K).le_opNorm z) (by positivity))) (by positivity)).trans
  linarith only [mul_le_mul_of_nonneg_right ha (norm_nonneg (L-K))]

lemma coeff_diff (hl : ‖L‖ ≤ B) (hk : ‖K‖ ≤ B) (a b : F) :
    ‖L.smulRight a - K.smulRight b‖ + ‖L-K‖ * ‖K.smulRight b‖ ≤
    (1+B) * (‖a-b‖ + ‖L-K‖ * ‖b‖) := by
  have he : L.smulRight a - K.smulRight b =
      L.smulRight (a-b) + (L-K).smulRight b := by
    ext x
    simp [smul_sub,sub_smul]
  rw [he]
  have ha := (coeff L (a-b)).trans (mul_le_mul_of_nonneg_right hl (norm_nonneg _))
  have hb := (coeff K b).trans (mul_le_mul_of_nonneg_right hk (norm_nonneg _))
  apply (add_le_add ((norm_add_le _ _).trans (add_le_add ha (coeff (L-K) b)))
    (mul_le_mul_of_nonneg_left hb (norm_nonneg _))).trans
  linarith [norm_nonneg (a-b)]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 160000 in
lemma jet_diff (hc : 0 < c) (hB : 0 ≤ B) (k j : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ L K : Form P, ‖L‖ ≤ B → ‖K‖ ≤ B →
      Damped A c L → Damped A c K → ∀ (a b : F) z, z ∈ thickening ((1:ℝ)/2) A →
      ‖z‖^k * ‖iteratedFDeriv ℝ j (signal L a - signal K b) z‖ ≤
        M * (‖a-b‖ + ‖L-K‖ * ‖b‖) := by
  induction j generalizing F with
  | zero =>
    obtain ⟨M,hM,h⟩ := weight (A := A) hc hB k
    obtain ⟨N,hN,hn⟩ := weighted_diff (A := A) hc hB k
    refine ⟨M+N,by positivity,?_⟩
    intro L K hl hk dl dk a b z hz
    rw [norm_iteratedFDeriv_zero,Pi.sub_apply]
    have he : signal L a z - signal K b z = Complex.exp (L z) • (a-b) +
        (Complex.exp (L z) - Complex.exp (K z)) • b := by
      simp [signal,smul_sub,sub_smul]
    rw [he]
    apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans
    rw [norm_smul,norm_smul,mul_add,← mul_assoc,← mul_assoc]
    apply (add_le_add (mul_le_mul_of_nonneg_right (h L hl dl z hz) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (hn L K hl hk dl dk z hz) (norm_nonneg _))).trans
    nlinarith [mul_nonneg hN (norm_nonneg (a-b)),
      mul_nonneg hM (mul_nonneg (norm_nonneg (L-K)) (norm_nonneg b))]
  | succ j ih =>
    obtain ⟨M,hM,h⟩ := ih (F := P →L[ℝ] F)
    refine ⟨M*(1+B),by positivity,?_⟩
    intro L K hl hk dl dk a b z hz
    have he : fderiv ℝ (signal L a - signal K b) =
        signal L (L.smulRight a) - signal K (K.smulRight b) := by
      funext w
      exact ((jet_step L a w).sub (jet_step K b w)).fderiv
    rw [← norm_iteratedFDeriv_fderiv,he,mul_assoc]
    exact (h L K hl hk dl dk _ _ z hz).trans
      (mul_le_mul_of_nonneg_left (coeff_diff hl hk a b) hM)
end Estimates

variable {A : Set P} {c B : ℝ}

def raw (A : Set P) (L : Form P) (z : P) :=
  cutoff A zero_lt_one z • Complex.exp (L z)

lemma raw_diff (A : Set P) (hc : 0 < c) (hB : 0 ≤ B) (k j : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ L K : Form P, ‖L‖ ≤ B → ‖K‖ ≤ B →
      Damped A c L → Damped A c K → ∀ a b : ℂ, ∀ z,
      ‖z‖^k * ‖iteratedFDeriv ℝ j
        (fun y => cutoff A zero_lt_one y • (signal L a - signal K b) y) z‖ ≤
        D * (‖a-b‖ + ‖L-K‖ * ‖b‖) := by
  obtain ⟨C,hC,h⟩ := cutoff_product (P := P) zero_lt_one j
  choose M hM he using fun i => jet_diff (A := A) (F := ℂ) hc hB k i
  have hs := Finset.sum_nonneg (s := Finset.range (j+1)) (fun i _ => hM i)
  refine ⟨C * ∑ i ∈ Finset.range (j+1), M i,mul_nonneg hC hs,?_⟩
  intro L K hl hk dl dk a b z
  rw [mul_assoc C]
  have hr (T : Form P) (v : ℂ) : ContDiff ℝ ∞ (signal T v) :=
    (show ContDiff ℝ ∞ (fun w => Complex.exp (T w)) from T.contDiff.cexp).mul (contDiff_const (c := v))
  apply h A _ ((hr L a).sub (hr K b)) k _ (by positivity) _ z
  intro i hi x hx
  apply (he i L K hl hk dl dk a b x hx).trans
  exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := M)
    (fun t _ => hM t) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))) (by positivity)

def test (hc : 0 < c) (L : Form P) (hd : Damped A c L) : SchwartzMap P ℂ where
  toFun := raw A L
  smooth' := (cutoff_smooth _ _).smul L.contDiff.cexp
  decay' := by
    intro k j
    obtain ⟨D,_,h⟩ := raw_diff A hc (norm_nonneg L) k j
    refine ⟨D,fun z => ?_⟩
    unfold raw
    simpa only [signal,Pi.sub_apply,smul_eq_mul,mul_one,mul_zero,sub_zero,sub_self,norm_one,norm_zero,zero_mul,add_zero] using! h L L le_rfl le_rfl hd hd 1 0 z

variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y]

lemma continuous_test (hc : 0 < c) {L : Y → Form P} (hl : Continuous L)
    (hd : ∀ y, Damped A c (L y)) :
    Continuous (fun y => test hc (L y) (hd y)) := by
  obtain ⟨R,hR⟩ := (isCompact_range hl.norm).bddAbove
  have hb (y : Y) : ‖L y‖ ≤ max R 0 :=
    (hR (Set.mem_range_self y)).trans (le_max_left _ _)
  apply continuous_iff_continuousAt.mpr
  intro x
  apply ((schwartz_withSeminorms ℂ P ℂ).tendsto_nhds _ _).mpr
  rintro ⟨k,j⟩ ε hε
  obtain ⟨D,hD,h⟩ := raw_diff A hc (le_max_right R 0) k j
  have ht : Tendsto (fun y => D * ‖L y - L x‖) (𝓝 x) (𝓝 0) := by
    simpa using ((hl.sub (continuous_const (y := L x))).norm.tendsto x).const_mul D
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with y hy
  apply lt_of_le_of_lt _ hy
  apply SchwartzMap.seminorm_le_bound ℂ k j _ (mul_nonneg hD (norm_nonneg _))
  intro z
  have eq : ⇑(test hc (L y) (hd y) - test hc (L x) (hd x)) =
      fun w => cutoff A zero_lt_one w • (signal (L y) (1 : ℂ) - signal (L x) (1 : ℂ)) w := by
    funext w
    change raw A (L y) w - raw A (L x) w = _
    simp [raw,signal,smul_sub]
  rw [eq]
  simpa only [sub_self,norm_zero,zero_add,norm_one,mul_one] using
    h (L y) (L x) (hb y) (hb x) (hd y) (hd x) 1 1 z

lemma test_near (hc : 0 < c) (L : Form P) (hd : Damped A c L) {z : P} (hz : z ∈ A) :
    ⇑(test hc L hd) =ᶠ[𝓝 z] (fun w => Complex.exp (L w)) := by
  have h : z ∈ thickening ((1:ℝ)/8) A :=
    mem_thickening_iff.mpr ⟨z,hz,by rw [dist_self]; norm_num⟩
  filter_upwards [isOpen_thickening.mem_nhds h] with w hw
  change cutoff A zero_lt_one w • Complex.exp (L w) = _
  rw [cutoff_one zero_lt_one hw,one_smul]

end
end TensorWightman.Residual
end

section
open MeasureTheory Set Filter Topology Metric
namespace TensorWightman.Residual
noncomputable section

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {A : Set P} {L K : Form P} {c : ℝ}

def interior (A : Set P) : Set (Form P) :=
  {L | ∃ c : ℝ, 0 < c ∧ Damped A c L}

lemma Damped.perturb (hd : Damped A c L) (hk : dist K L < c/2) :
    Damped A (c/2) K := by
  intro p hp
  have h := (Complex.re_le_norm ((K-L) p)).trans ((K-L).le_opNorm p)
  rw [dist_eq_norm] at hk
  rw [sub_apply,Complex.sub_re] at h
  linarith [hd p hp,mul_le_mul_of_nonneg_right hk.le (norm_nonneg p)]

lemma interior_open (A : Set P) : IsOpen (interior A) := by
  apply Metric.isOpen_iff.mpr
  rintro L ⟨c,hc,hd⟩
  exact ⟨c/2,half_pos hc,fun _ hk => ⟨c/2,half_pos hc,hd.perturb hk⟩⟩

lemma interior_convex (A : Set P) : Convex ℝ (interior A) := by
  rintro L ⟨c,hc,hl⟩ K ⟨d,hd,hk⟩ a b ha hb he
  have hp := lt_min hc hd
  refine ⟨min c d,hp,fun p h => ?_⟩
  have h₁ := (hl p h).trans (neg_le_neg (mul_le_mul_of_nonneg_right
    (min_le_left c d) (norm_nonneg _)))
  have h₂ := (hk p h).trans (neg_le_neg (mul_le_mul_of_nonneg_right
    (min_le_right c d) (norm_nonneg _)))
  simp only [add_apply,smul_apply,
    Complex.add_re,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero]
  nlinarith [mul_le_mul_of_nonneg_left h₁ ha,mul_le_mul_of_nonneg_left h₂ hb,
    congrArg (fun t => t * (min c d * ‖p‖)) he]

variable [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]

open scoped Classical in
def packet (A : Set P) (L : Form P) : SchwartzMap P ℂ :=
  if h : L ∈ interior A then test h.choose_spec.1 L h.choose_spec.2 else 0

lemma packet_apply (h : L ∈ interior A) (p : P) :
    packet A L p = cutoff A zero_lt_one p • Complex.exp (L p) := by
  rw [packet,dite_eq_left h]
  rfl

lemma packet_near (h : L ∈ interior A) {p : P} (hp : p ∈ A) :
    ⇑(packet A L) =ᶠ[𝓝 p] fun y => Complex.exp (L y) := by
  rw [packet,dite_eq_left h]
  exact test_near _ _ _ hp

theorem packet_cont (h : L ∈ interior A) : ContinuousAt (packet A) L := by
  obtain ⟨c,hc,hd⟩ := h
  let U := closedBall L (c/4)
  let : CompactSpace U := isCompact_iff_compactSpace.mp (isCompact_closedBall L (c/4))
  have hh (u : U) : Damped A (c/2) u.val :=
    hd.perturb ((mem_closedBall.mp u.property).trans_lt (by linarith))
  have ht := continuous_test (A := A) (half_pos hc) (L := fun u : U => u.val)
    continuous_subtype_val hh
  have he : Continuous (fun u : U => packet A u.val) := by
    convert ht using 1
    funext u
    apply SchwartzMap.ext
    exact fun p => packet_apply ⟨_,half_pos hc,hh u⟩ p
  have hct : ContinuousOn (packet A) U := continuousOn_iff_continuous_domRestrict.mpr he
  exact hct.continuousAt
    (closedBall_mem_nhds L (by positivity : 0 < c/4))

def line (L K : Form P) (z : ℂ) := L + z • K
def domain (A : Set P) (L K : Form P) := line L K ⁻¹' interior A

omit [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P] in
lemma line_cont (L K : Form P) : Continuous (line L K) :=
  continuous_const.add (continuous_id.smul continuous_const)

omit [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P] in
lemma domain_open (A : Set P) (L K : Form P) : IsOpen (domain A L K) :=
  (interior_open A).preimage (line_cont _ _)

omit [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P] in
lemma domain_connected (A : Set P) (L K : Form P) :
    IsPreconnected (domain A L K) := by
  apply Convex.isPreconnected
  intro x hx y hy a b ha hb he
  have h := interior_convex A hx hy ha hb he
  have he' : line L K (a • x + b • y) = a • line L K x + b • line L K y := by
    ext1 p
    simp only [line,add_apply,smul_apply,
      add_smul,smul_add,smul_assoc]
    rw [add_add_add_comm,← add_smul,he,one_smul]
  exact show line L K _ ∈ _ from he'.symm ▸ h

theorem line_analytic (W : SchwartzMap P ℂ →L[ℂ] ℂ) :
    AnalyticOnNhd ℂ (fun z => W (packet A (line L K z))) (domain A L K) := by
  intro z hz
  obtain ⟨r,hr,hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((domain_open A L K).mem_nhds hz)
  apply SchwartzIntegral.analytic W (G := fun z => packet A (line L K z)) _ hr
  · intro p
    have hall : Differentiable ℂ (fun w : ℂ =>
        cutoff A zero_lt_one p • Complex.exp (L p + w * K p)) := by
      simp only [Complex.real_smul]
      exact (differentiable_const _).mul ((differentiable_const _).add
        (differentiable_id.mul (differentiable_const _))).cexp
    have he (w : ℂ) (hw : w ∈ closedBall z r) :
        packet A (line L K w) p =
          cutoff A zero_lt_one p • Complex.exp (L p + w * K p) := packet_apply (hr' hw) _
    refine ⟨?_,?_⟩
    · exact hall.differentiableOn.congr (fun w hw => he w (ball_subset_closedBall hw))
    · rw [closure_ball z hr.ne']
      exact hall.continuous.continuousOn.congr he
  · intro u hu
    exact ((packet_cont (hr' hu)).comp (line_cont L K).continuousAt).continuousWithinAt

theorem line_zero (W : SchwartzMap P ℂ →L[ℂ] ℂ)
    (hl : L ∈ interior A) {z : ℂ} (hz : line L K z ∈ interior A)
    (h : ∀ᶠ t : ℝ in 𝓝 0, W (packet A (line L K t)) = 0) :
    W (packet A (line L K z)) = 0 := by
  let g := fun u => W (packet A (line L K u))
  have hc : (0:ℂ) ∈ closure ({u | g u = 0} \ {0}) := by
    obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp h
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨b,hb,hb'⟩ := exists_between (lt_min hr hε)
    have hm : b ∈ ball (0:ℝ) r := by
      rw [mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos hb]
      exact (lt_min_iff.mp hb').1
    refine ⟨↑b,⟨hr' hm,Complex.ofReal_ne_zero.mpr hb.ne'⟩,?_⟩
    rw [dist_zero_left,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb]
    exact (lt_min_iff.mp hb').2
  have h₀ : 0 ∈ domain A L K := by
    change L + (0 : ℂ) • K ∈ interior A
    rw [show (0:ℂ) • K = 0 from by ext1 p; simp,add_zero]
    exact hl
  exact (line_analytic W).eqOn_of_preconnected_of_mem_closure (analyticOnNhd_const (v := 0))
    (domain_connected A L K) h₀ hc hz

end
end TensorWightman.Residual
end

section
open MeasureTheory Set Filter Topology
namespace TensorWightman.Residual
open SchwartzIntegral
noncomputable section

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
    [IsScalarTower ℝ ℂ F]
  {A : Set P} {L : Form P}

set_option maxHeartbeats 900000 in
lemma jet_size (L : Form P) (a : F) (p : P) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (signal L a) p‖ ≤ ‖Complex.exp (L p)‖ * ‖L‖^j * ‖a‖ := by
  induction j generalizing F with
  | zero => rw [norm_iteratedFDeriv_zero,signal,norm_smul,pow_zero,mul_one]
  | succ j ih =>
    have he : fderiv ℝ (signal L a) = signal L (L.smulRight a) :=
      funext fun y => (jet_step L a y).fderiv
    rw [← norm_iteratedFDeriv_fderiv,he,pow_succ,← mul_assoc, mul_assoc _ ‖L‖]
    exact (ih (L.smulRight a)).trans (mul_le_mul_of_nonneg_left (coeff L a) (by positivity))

lemma exp_jet (L : Form P) (p : P) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun y => Complex.exp (L y)) p‖ ≤ ‖Complex.exp (L p)‖ * ‖L‖^j := by
  have he : signal L (1:ℂ) = fun y => Complex.exp (L y) := by funext y; simp [signal]
  simpa only [he,norm_one,mul_one] using jet_size L (1 : ℂ) p j

lemma translate_power (L : Form P) (K : H →L[ℝ] Form P) (v : H) (i j : ℕ) (hij : i ≤ j) :
    ‖L + K v‖^i ≤ (1 + ‖L‖ + ‖K‖)^j * (1 + ‖v‖^j) := by
  let R := max 1 ‖v‖
  have hr : 1 ≤ R := le_max_left _ _
  have hv : ‖v‖ ≤ R := le_max_right _ _
  have hb : ‖L + K v‖ ≤ (1 + ‖L‖ + ‖K‖) * R := by
    apply (norm_add_le _ _).trans
    apply (add_le_add_right (K.le_opNorm v) _).trans
    nlinarith [norm_nonneg L,norm_nonneg K]
  have hR : R^j ≤ 1 + ‖v‖^j := by
    rcases le_total ‖v‖ 1 with h|h
    · simp [R,max_eq_left h,show 0 ≤ ‖v‖^j by positivity]
    · simp [R,max_eq_right h]
  apply (pow_le_pow_left₀ (norm_nonneg _) hb i).trans
  apply (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le
    (show 1 ≤ 1 + ‖L‖ + ‖K‖ by linarith [norm_nonneg L,norm_nonneg K]) hr) hij).trans
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left hR (by positivity)

variable {K : H →L[ℝ] Form P}

lemma translate_mem (hl : L ∈ interior A) (hi : ∀ v p, (K v p).re = 0) (v : H) :
    L + K v ∈ interior A := by
  obtain ⟨c,hc,h⟩ := hl
  refine ⟨c,hc,fun p hp => ?_⟩
  simpa only [add_apply,Complex.add_re,hi,add_zero] using h p hp

variable [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]

set_option maxHeartbeats 900000 in
theorem translate_bound (hl : L ∈ interior A) (hi : ∀ v p, (K v p).re = 0)
    (k j : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ v : H, sn k j (packet A (L + K v)) ≤ B * (1 + ‖v‖^j) := by
  have hm := translate_mem hl hi
  obtain ⟨c,hc,h⟩ := hl
  obtain ⟨M,hM,hb⟩ := weight (A := A) hc (norm_nonneg L) k
  obtain ⟨C,hC,hcut⟩ := cutoff_product (P := P) zero_lt_one j
  refine ⟨C*(M*(1 + ‖L‖ + ‖K‖)^j),by positivity,fun v => ?_⟩
  rw [mul_assoc C,mul_assoc M]
  apply SchwartzMap.seminorm_le_bound ℂ k j _ (by positivity)
  intro p
  rw [show ⇑(packet A (L + K v)) = _ from funext (packet_apply (hm v))]
  apply hcut A _ (L + K v).contDiff.cexp k _ (by positivity) _ p
  intro i hij x hx
  apply (mul_le_mul_of_nonneg_left (exp_jet _ _ _) (by positivity)).trans
  rw [← mul_assoc]
  have he : ‖Complex.exp ((L + K v) x)‖ = ‖Complex.exp (L x)‖ := by
    rw [Complex.norm_exp,Complex.norm_exp,add_apply,
      Complex.add_re,hi,add_zero]
  rw [he]
  exact mul_le_mul (hb L le_rfl h x hx) (translate_power L K v i j hij) (by positivity) hM

variable [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]

theorem translated_tests (hl : L ∈ interior A) (hi : ∀ v p, (K v p).re = 0)
    (φ : SchwartzMap H ℂ) (μ : Measure H) [μ.IsAddHaarMeasure] :
    SummableTests μ (fun v => φ v • packet A (L + K v)) := by
  have hc : Continuous (fun v => packet A (L + K v)) :=
    continuous_iff_continuousAt.mpr fun v =>
      (packet_cont (translate_mem hl hi v)).comp (f := fun w => L + K w)
        (continuous_const.add K.continuous).continuousAt
  have hF := φ.continuous.smul hc
  refine ⟨hF,fun k j => ?_⟩
  obtain ⟨B,_,hb⟩ := translate_bound hl hi k j
  have h₁ := (φ.integrable (μ := μ)).norm
  have h₂ := SchwartzMap.integrable_pow_mul μ φ j
  apply ((h₁.add h₂).const_mul B).mono' ((sn_cont k j).comp hF).aestronglyMeasurable
  filter_upwards with v
  rw [Function.comp_apply,Real.norm_of_nonneg (apply_nonneg _ _)]
  change sn k j (φ v • packet A (L + K v)) ≤ _
  rw [map_smul_eq_mul]
  apply (mul_le_mul_of_nonneg_left (hb v) (norm_nonneg _)).trans
  simp only [Pi.add_apply]
  exact le_of_eq (by ring)

end
end TensorWightman.Residual
end

section
open Set Filter Topology MeasureTheory
namespace TensorWightman.Intervals
noncomputable section
open Profile Pairing Reduction Residual Spectrum ContinuousLinearMap

def exponent (t : ℝ) (x : Space3) : Form Four :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => ↑(-(t*p.1)) + Complex.I * ↑(dot p.2 x)
      map_add' := by intro p q; simp [dot]; ring
      map_smul' := by intro r p; simp [dot,Complex.real_smul]; ring }

lemma exponent_re (t : ℝ) (x : Space3) (p : Four) :
    (exponent t x p).re = -(t*p.1) := by
  change ((↑(-(t*p.1)) : ℂ) + Complex.I * ↑(dot p.2 x)).re = _
  simp

end
end TensorWightman.Intervals
end

section
open Filter Topology Set Metric
namespace TensorWightman.Carriers
noncomputable section
open Reduction
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
  {A B : Set P} {W : SchwartzMap P ℂ →L[ℂ] ℂ} {τ : ℝ}

def bound (f : SchwartzMap P ℂ) (k j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (j+1), SchwartzMap.seminorm ℂ k i f

omit [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P] in
lemma bound_nonneg (f : SchwartzMap P ℂ) (k j : ℕ) : 0 ≤ bound f k j :=
  Finset.sum_nonneg fun _ _ => apply_nonneg _ _

omit [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P] in
lemma bounded (f : SchwartzMap P ℂ) (k j i : ℕ) (hi : i ≤ j) (x : P) :
    ‖x‖^k * ‖iteratedFDeriv ℝ i f x‖ ≤ bound f k j :=
  (SchwartzMap.le_seminorm ℂ k i f x).trans
    (Finset.single_le_sum (f := fun n => SchwartzMap.seminorm ℂ k n f)
      (fun _ _ => apply_nonneg _ _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))

def cut (A : Set P) (ht : 0 < τ) (f : SchwartzMap P ℂ) : SchwartzMap P ℂ where
  toFun x := Residual.cutoff A ht x • f x
  smooth' := (Residual.cutoff_smooth A ht).smul f.smooth'
  decay' := by
    intro k j
    obtain ⟨C,_,h⟩ := Residual.cutoff_product (P := P) ht j
    exact ⟨_,h A _ f.smooth' k _ (bound_nonneg f k j)
      (fun i hi x _ => bounded f k j i hi x)⟩

lemma near (ht : 0 < τ) (f : SchwartzMap P ℂ) {x : P} (hx : x ∈ A) :
    ⇑(cut A ht f) =ᶠ[𝓝 x] ⇑f := by
  have h : x ∈ thickening (τ/8) A :=
    mem_thickening_iff.mpr ⟨x,hx,by rw [dist_self]; positivity⟩
  filter_upwards [isOpen_thickening.mem_nhds h] with y hy
  change Residual.cutoff A ht y • f y = _
  rw [Residual.cutoff_one ht hy,one_smul]

def tail (f : SchwartzMap P ℂ) (r : ℝ) :=
  cut {x : P | r ≤ ‖x‖} zero_lt_one f

lemma compact (f : SchwartzMap P ℂ) (r : ℝ) : HasCompactSupport ⇑(f - tail f r) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : P) r)
  intro x hx
  rw [mem_closedBall,dist_zero_right]
  by_contra h
  have he := near (A := {x : P | r ≤ ‖x‖}) zero_lt_one f (x := x) (le_of_not_ge h)
  exact hx (sub_eq_zero.mpr he.eq_of_nhds.symm)

/-- The extra weight k+1 pays for removing the tail in seminorm (k,j). -/
lemma tail_small (f : SchwartzMap P ℂ) :
    Tendsto (tail f) atTop (𝓝 0) := by
  apply ((schwartz_withSeminorms ℂ P ℂ).tendsto_nhds _ _).mpr
  rintro ⟨k,j⟩ ε hε
  obtain ⟨C,hC,h⟩ := Residual.cutoff_product (P := P) zero_lt_one j
  let b := ε / (C+1)
  have hb : 0 < b := by dsimp [b]; positivity
  have he : C*b < ε := by
    have ht : (C+1)*b = ε := mul_div_cancel₀ ε (by positivity : C+1 ≠ 0)
    linarith
  filter_upwards [eventually_ge_atTop (bound f (k+1) j / b + 1)] with r hr
  rw [sub_zero]
  apply lt_of_le_of_lt _ he
  apply SchwartzMap.seminorm_le_bound ℂ k j _ (mul_nonneg hC hb.le)
  apply h {x : P | r ≤ ‖x‖} _ f.smooth' k b hb.le
  intro i hi x hx
  obtain ⟨y,hy,hxy⟩ := mem_thickening_iff.mp hx
  change r ≤ ‖y‖ at hy
  rw [dist_comm,dist_eq_norm] at hxy
  have hx' : bound f (k+1) j / b < ‖x‖ := by linarith [norm_sub_norm_le y x]
  have hp := lt_of_le_of_lt (div_nonneg (bound_nonneg f (k+1) j) hb.le) hx'
  apply le_of_mul_le_mul_left _ hp
  have ht := (bounded f (k+1) j i hi x).trans (div_le_iff₀ hb |>.mp hx'.le)
  rw [← mul_assoc,← pow_succ']
  exact ht

def OnCompact (A : Set P) (W : SchwartzMap P ℂ →L[ℂ] ℂ) :=
  ∀ f : SchwartzMap P ℂ, HasCompactSupport ⇑f →
    (∀ z ∈ A, ⇑f =ᶠ[𝓝 z] (fun _ => 0)) → W f = 0

set_option maxHeartbeats 900000 in
lemma compact_inter (wa : OnCompact A W) (wb : OnCompact B W)
    (ha : IsClosed A) (hb : IsClosed B) (f : SchwartzMap P ℂ)
    (hf : HasCompactSupport ⇑f)
    (hz : ∀ x ∈ A ∩ B, ⇑f =ᶠ[𝓝 x] (fun _ => 0)) : W f = 0 := by
  let K := tsupport ⇑f ∩ A
  have hk : IsCompact K := IsCompact.inter_right hf ha
  have hd : K ⊆ Bᶜ := by
    intro x hx h
    exact (notMem_tsupport_iff_eventuallyEq.mpr (hz x ⟨hx.2,h⟩)) hx.1
  obtain ⟨δ,hδ,hs⟩ := hk.exists_thickening_subset_open hb.isOpen_compl hd
  have hcut : HasCompactSupport ⇑(cut K hδ f) :=
    hf.smul_left (f := Residual.cutoff K hδ)
  have he : W (f - cut K hδ f) = 0 := by
    have hdiff : HasCompactSupport (⇑f - ⇑(cut K hδ f)) := by
      rw [sub_eq_add_neg]
      exact hf.add hcut.neg
    refine wa (f - cut K hδ f) hdiff ?_
    intro x hx
    by_cases ht : x ∈ tsupport ⇑f
    · filter_upwards [near (A := K) hδ f (x := x) ⟨ht,hx⟩] with y hy
      exact sub_eq_zero.mpr hy.symm
    · filter_upwards [notMem_tsupport_iff_eventuallyEq.mp ht] with y hy
      change f y - Residual.cutoff K hδ y • f y = 0
      change f y = 0 at hy
      rw [hy,smul_zero,sub_zero]
  have hw : W (cut K hδ f) = 0 := by
    refine wb (cut K hδ f) hcut ?_
    intro x hx
    have hn : x ∉ tsupport (Residual.cutoff K hδ) := by
      intro ht
      obtain ⟨z,hz,hdz⟩ := mem_thickening_iff.mp (Residual.cutoff_support K hδ ht)
      exact hs (mem_thickening_iff.mpr ⟨z,hz,by linarith⟩) hx
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hn] with y hy
    change Residual.cutoff K hδ y • f y = 0
    change Residual.cutoff K hδ y = 0 at hy
    rw [hy,zero_smul]
  rwa [map_sub,hw,sub_zero] at he

theorem inter (wa : OnCompact A W) (wb : OnCompact B W)
    (ha : IsClosed A) (hb : IsClosed B) : Carried (A ∩ B) W := by
  intro f hf
  have he (r : ℝ) : W (tail f r) = W f := by
    symm
    rw [← sub_eq_zero,← map_sub]
    apply compact_inter wa wb ha hb _ (compact f r)
    intro x hx
    filter_upwards [hf x hx] with y hy
    change f y - Residual.cutoff {x : P | r ≤ ‖x‖} zero_lt_one y • f y = 0
    rw [hy,smul_zero,sub_zero]
  have ht := (W.continuous.tendsto 0).comp (tail_small f)
  rw [map_zero] at ht
  exact tendsto_nhds_unique (show Tendsto (W ∘ tail f) atTop (𝓝 (W f)) by
    simpa only [Function.comp_def,he] using
      (tendsto_const_nhds (x := W f) (f := (atTop : Filter ℝ)))) ht

end
end TensorWightman.Carriers

open Filter Topology Set MeasureTheory
open scoped InnerProductSpace
namespace TensorWightman.Vacuum
noncomputable section
open Intervals Reduction Spectrum Operator

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

structure State (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  Ω : E
  unit : ‖Ω‖ = 1

namespace State
variable (o : State E)

def P : Op E := (innerSL ℂ o.Ω).smulRight o.Ω
def Q : Op E := 1 - o.P

lemma project (u : E) : o.P u = ⟪o.Ω,u⟫_ℂ • o.Ω := rfl

lemma normalized : ⟪o.Ω,o.Ω⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K,o.unit]
  simp

lemma fix : o.P o.Ω = o.Ω := by rw [project,normalized,one_smul]

lemma symmetric (u v : E) : ⟪o.P u,v⟫_ℂ = ⟪u,o.P v⟫_ℂ := by
  rw [project,project,inner_smul_left,inner_smul_right,inner_conj_symm,mul_comm]

lemma orthogonal (u : E) : ⟪o.Ω,o.Q u⟫_ℂ = 0 := by
  change ⟪o.Ω,u - o.P u⟫_ℂ = 0
  rw [inner_sub_right,← symmetric,fix,sub_self]

end State

end
end TensorWightman.Vacuum
end
