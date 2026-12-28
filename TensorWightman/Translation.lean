module

public import TensorWightman.Cyclic

@[expose] public section

open scoped ContDiff

/-! Translation phases, spectral vectors and the time-last coordinates. -/
section
open MeasureTheory Set Filter Topology Metric
open scoped Real
noncomputable section
namespace TensorWightman.QFT.Boundary
open Residual
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {L : Form P} {S : Set P}

def delta (L : Form P) (s : ℝ) (p : P) : ℂ := Complex.exp ((s • L) p) - 1

def Nonpositive (S : Set P) (L : Form P) : Prop := ∀ p ∈ S, (L p).re ≤ 0

lemma collar (hl : Nonpositive S L) {s : ℝ} (hs : s ∈ Ioc 0 1) {p : P}
    (hp : p ∈ thickening (1/2 : ℝ) S) :
    ‖Complex.exp ((s • L) p)‖ ≤ Real.exp ‖L‖ := by
  obtain ⟨q,hq,hpq⟩ := mem_thickening_iff.mp hp
  rw [dist_eq_norm] at hpq
  have hb := (L.le_opNorm (p-q)).trans (mul_le_of_le_one_right (norm_nonneg _)
    (show ‖p-q‖ ≤ 1 by linarith))
  have hc : (L (p-q)).re ≤ ‖L‖ := (Complex.re_le_norm _).trans hb
  rw [map_sub,Complex.sub_re] at hc
  have hp' : (L p).re ≤ ‖L‖ := by linarith [hl q hq]
  rw [show ‖Complex.exp ((s • L) p)‖ = _ from Complex.norm_exp _]
  apply Real.exp_le_exp.mpr
  simp only [smul_apply,Complex.real_smul,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact (mul_le_mul_of_nonneg_left hp' hs.1.le).trans
    (mul_le_of_le_one_left (norm_nonneg _) hs.2)

lemma delta_smooth (L : Form P) (s : ℝ) : ContDiff ℝ ∞ (delta L s) :=
  (s • L).contDiff.cexp.sub contDiff_const

/-- Even the undifferentiated exponential difference only costs one
extra power of the momentum. Every higher derivative supplies s. -/
lemma delta_jet (hl : Nonpositive S L) (i : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Ioc (0:ℝ) 1, ∀ p ∈ thickening (1/2 : ℝ) S,
      ‖iteratedFDeriv ℝ i (delta L s) p‖ ≤ s * B * (1+‖p‖) := by
  cases i with
  | zero =>
    refine ⟨2 * (Real.exp ‖L‖ + 1) * ‖L‖,by positivity,?_⟩
    intro s hs p hp
    rw [norm_iteratedFDeriv_zero,delta]
    have he := exp_diff ((s • L) p) 0
    rw [Complex.exp_zero,norm_one,sub_zero] at he
    have hb := (s • L).le_opNorm p
    rw [show ‖s • L‖ = ‖s‖ * ‖L‖ from norm_smul s L,Real.norm_of_nonneg hs.1.le] at hb
    apply he.trans
    have h2 := mul_le_mul_of_nonneg_left (add_le_add_left (collar hl hs hp) 1)
      (by norm_num : (0:ℝ) ≤ 2)
    apply (mul_le_mul h2 hb (norm_nonneg _) (by positivity)).trans
    have := hs.1
    nlinarith only [show 0 ≤ 2 * (Real.exp ‖L‖ + 1) * s * ‖L‖ by positivity]
  | succ i =>
    refine ⟨Real.exp ‖L‖ * ‖L‖^(i+1),by positivity,?_⟩
    intro s hs p hp
    have he : fderiv ℝ (delta L s) = fderiv ℝ (fun z => Complex.exp ((s • L) z)) :=
      funext fun _ => fderiv_sub_const _
    rw [← norm_iteratedFDeriv_fderiv,he,norm_iteratedFDeriv_fderiv]
    apply (exp_jet _ _ _).trans
    rw [show ‖s • L‖ = ‖s‖ * ‖L‖ from norm_smul s L,Real.norm_of_nonneg hs.1.le,mul_pow]
    have hp' : s^(i+1) ≤ s := by
      rw [pow_succ]
      exact mul_le_of_le_one_left hs.1.le (pow_le_one₀ (n := i) hs.1.le hs.2)
    have hpow := mul_le_mul_of_nonneg_right hp' (pow_nonneg (norm_nonneg L) (i+1))
    apply (mul_le_mul (collar hl hs hp) hpow (by have := hs.1; positivity) (by positivity)).trans
    rw [mul_left_comm]
    exact le_mul_of_one_le_right (by have := hs.1; positivity)
      (le_add_of_nonneg_right (norm_nonneg _))
def cost (f : SchwartzMap P ℂ) (k j : ℕ) : ℝ :=
  SchwartzMap.seminorm ℂ k j f + SchwartzMap.seminorm ℂ (k+1) j f

lemma cost_nn (f : SchwartzMap P ℂ) (k j : ℕ) : 0 ≤ cost f k j :=
  add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)

lemma cost_le (f : SchwartzMap P ℂ) (k j : ℕ) (p : P) :
    (1 + ‖p‖) * (‖p‖ ^ k * ‖iteratedFDeriv ℝ j f p‖) ≤ cost f k j := by
  rw [cost]
  have h := add_le_add (SchwartzMap.le_seminorm ℂ k j f p)
    (SchwartzMap.le_seminorm ℂ (k+1) j f p)
  rw [pow_succ] at h
  exact le_trans (le_of_eq (by ring)) h

lemma mul_jet (hl : Nonpositive S L) (f : SchwartzMap P ℂ) (k j : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Ioc (0:ℝ) 1, ∀ p ∈ thickening (1/2 : ℝ) S,
      ‖p‖ ^ k * ‖iteratedFDeriv ℝ j (fun q => delta L s q * f q) p‖ ≤ s * B := by
  choose M hM h using delta_jet hl
  refine ⟨∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) * M i * cost f k (j-i),
    Finset.sum_nonneg (fun i _ => mul_nonneg (mul_nonneg (by positivity) (hM i))
      (cost_nn _ _ _)),?_⟩
  intro s hs p hp
  apply (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_mul_le (delta_smooth L s)
    f.smooth' p (n := j) (mod_cast le_top)) (by positivity)).trans
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have ht := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h i s hs p hp) (Nat.cast_nonneg (α := ℝ) (j.choose i)))
    (norm_nonneg (iteratedFDeriv ℝ (j-i) f p))) (pow_nonneg (norm_nonneg p) k)
  apply ht.trans
  have hp' : 0 ≤ s * ((j.choose i : ℝ) * M i) :=
    mul_nonneg hs.1.le (mul_nonneg (by positivity) (hM i))
  have hb := mul_le_mul_of_nonneg_left (cost_le f k (j-i) p) hp'
  linarith only [hb]

variable [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]

/-- Pointwise formula used only for positive damping. -/
def DampedFamily (S : Set P) (L : Form P) (f : SchwartzMap P ℂ)
    (F : ℝ → SchwartzMap P ℂ) : Prop := ∀ s : ℝ, 0 < s → ∀ p,
  F s p = Residual.cutoff S zero_lt_one p • (Complex.exp ((s • L) p) * f p)

variable {f : SchwartzMap P ℂ} {F : ℝ → SchwartzMap P ℂ}

theorem seminorm_error (hl : Nonpositive S L) (hf : DampedFamily S L f F) (k j : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Ioc (0:ℝ) 1,
      SchwartzMap.seminorm ℂ k j (F s - Carriers.cut S zero_lt_one f) ≤ s * B := by
  choose B hB hb using mul_jet hl f k
  let M := ∑ i ∈ Finset.range (j+1), B i
  have hm : 0 ≤ M := Finset.sum_nonneg (fun i _ => hB i)
  obtain ⟨C,hC,hc⟩ := Residual.cutoff_product (P := P) zero_lt_one j
  refine ⟨C*M,mul_nonneg hC hm,?_⟩
  intro s hs
  rw [mul_left_comm]
  have hs' := hs.1.le
  apply SchwartzMap.seminorm_le_bound ℂ k j _ (mul_nonneg hC (mul_nonneg hs' hm))
  intro p
  have he : ⇑(F s - Carriers.cut S zero_lt_one f) =
      fun q => Residual.cutoff S zero_lt_one q • (delta L s q * f q) := by
    funext q
    change F s q - Residual.cutoff S zero_lt_one q • f q = _
    rw [hf s hs.1,delta,sub_mul,one_mul,smul_sub]
  rw [he]
  apply hc S _ ((delta_smooth L s).mul f.smooth') k _ (mul_nonneg hs' hm) _ p
  intro i hij q hq
  exact (hb i s hs q hq).trans (mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := B) (fun i _ => hB i)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hij))) hs')
theorem test_limit (hl : Nonpositive S L) (hf : DampedFamily S L f F) :
    Tendsto F (𝓝[>] 0) (𝓝 (Carriers.cut S zero_lt_one f)) := by
  apply ((schwartz_withSeminorms ℂ P ℂ).tendsto_nhds _ _).mpr
  rintro ⟨k,j⟩ ε hε
  obtain ⟨B,_,hb⟩ := seminorm_error hl hf k j
  have ht : Tendsto (fun s : ℝ => s * B) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Pi.mul_apply,id_eq,zero_mul] using!
      ((continuous_id.mul (continuous_const (y := B))).tendsto (0:ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  have hu : ∀ᶠ s : ℝ in 𝓝[>] 0, s ≤ 1 :=
    eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds zero_lt_one)
  filter_upwards [self_mem_nhdsWithin,hu,ht.eventually (gt_mem_nhds hε)] with s hs hs' he
  exact (hb s ⟨hs,hs'⟩).trans_lt he

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H] {K : H →L[ℝ] Form P}

omit [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P] in
lemma scale_interior (hl : L ∈ Residual.interior S) {s : ℝ} (hs : 0 < s) :
    s • L ∈ Residual.interior S := by
  obtain ⟨c,hc,hd⟩ := hl
  refine ⟨s*c,mul_pos hs hc,fun p hp => ?_⟩
  simp only [smul_apply,Complex.real_smul,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,mul_assoc]
  simpa only [mul_neg] using! mul_le_mul_of_nonneg_left (hd p hp) hs.le

omit [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P] in
lemma nonpositive (hl : L ∈ Residual.interior S) : Nonpositive S L := by
  obtain ⟨c,hc,hd⟩ := hl
  exact fun p hp => (hd p hp).trans (neg_nonpos.mpr (mul_nonneg hc.le (norm_nonneg p)))

/-- Weak real-time boundary in any finite number of variables. The
Fourier normalization is isolated in the pointwise equality hf. -/
theorem weak_limit (μ : Measure H) [μ.IsAddHaarMeasure] (φ : SchwartzMap H ℂ)
    (hl : L ∈ Residual.interior S) (hi : ∀ v p, (K v p).re = 0)
    (hf : ∀ p, (∫ v, φ v * Complex.exp (K v p) ∂μ) = f p)
    (W : SchwartzMap P ℂ →L[ℂ] ℂ) (hs : Carriers.OnCompact S W) (hc : IsClosed S) :
    Tendsto (fun s : ℝ => ∫ v, φ v * W (packet S (s • L + K v)) ∂μ)
      (𝓝[>] 0) (𝓝 (W f)) := by
  classical
  let F (s : ℝ) := if hh : 0 < s then
    (translated_tests (scale_interior hl hh) hi φ μ).test else 0
  have he : DampedFamily S L f F := by
    intro s h p
    rw [show F s = _ from dite_eq_left h]
    change (∫ v, φ v • packet S (s • L + K v) p ∂μ) = _
    rw [← hf,← integral_const_mul,← integral_smul]
    apply integral_congr_ae
    filter_upwards with v
    rw [packet_apply (translate_mem (scale_interior hl h) hi v),
      add_apply,Complex.exp_add]
    simp only [Complex.real_smul,smul_eq_mul]
    ring
  have ht := (W.continuous.tendsto _).comp (test_limit (nonpositive hl) he)
  have hw : W (Carriers.cut S zero_lt_one f) = W f :=
    germ_eq hs hc (fun _ hp => Carriers.near _ _ hp)
  rw [hw] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with s h
  change 0 < s at h
  simp only [Function.comp_apply,F,dite_eq_left h,SchwartzIntegral.interchange,_root_.map_smul,smul_eq_mul]

end TensorWightman.QFT.Boundary
end
end

section
open MeasureTheory Filter Topology Set Function
open scoped Real FourierTransform
noncomputable section
namespace TensorWightman.QFT.Modulation
open Residual SchwartzIntegral
open Boundary (cost cost_nn cost_le)
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {L : Form P} {K : H →L[ℝ] Form P}

def budget (f : SchwartzMap P ℂ) (k j : ℕ) :=
  ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) * cost f k (j-i)

lemma budget_nonneg (f : SchwartzMap P ℂ) (k j : ℕ) : 0 ≤ budget f k j :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (cost_nn _ _ _)

lemma product_jet {g : P → ℂ} (hg : ContDiff ℝ ∞ g) (f : SchwartzMap P ℂ) (k j : ℕ)
    {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ i ≤ j, ∀ p : P, ‖iteratedFDeriv ℝ i g p‖ ≤ B * (1 + ‖p‖)) (p : P) :
    ‖p‖^k * ‖iteratedFDeriv ℝ j (fun x => g x * f x) p‖ ≤ B * budget f k j := by
  apply (mul_le_mul_of_nonneg_left
    (norm_iteratedFDeriv_mul_le hg f.smooth' p (n := j) (mod_cast le_top)) (by positivity)).trans
  rw [budget,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have ht := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hb i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) p)
      (Nat.cast_nonneg (α := ℝ) (j.choose i)))
    (norm_nonneg (iteratedFDeriv ℝ (j-i) f p))) (pow_nonneg (norm_nonneg p) k)
  apply ht.trans
  have hc := mul_le_mul_of_nonneg_left (cost_le f k (j-i) p)
    (mul_nonneg hB (Nat.cast_nonneg (α := ℝ) (j.choose i)))
  linarith only [hc]

def Pure (K : H →L[ℝ] Form P) := ∀ v p, (K v p).re = 0

lemma norm_exp (h : Pure K) (v : H) (p : P) : ‖Complex.exp (K v p)‖ = 1 := by
  rw [show ‖Complex.exp _‖ = _ from Complex.norm_exp _,h,Real.exp_zero]

lemma exp_bound (h : Pure K) (v : H) (j : ℕ) :
    ∀ i ≤ j, ∀ p : P, ‖iteratedFDeriv ℝ i (fun x => Complex.exp (K v x)) p‖ ≤
      ((1 + ‖K‖)^j * (1 + ‖v‖^j)) * (1 + ‖p‖) := by
  intro i hi p
  apply (exp_jet (K v) p i).trans
  rw [norm_exp h,one_mul]
  have hh := translate_power (0:Form P) K v i j hi
  rw [zero_add,norm_zero,add_zero] at hh
  exact hh.trans (le_mul_of_one_le_right (by positivity) (by simp))

def shift (h : Pure K) (f : SchwartzMap P ℂ) (v : H) : SchwartzMap P ℂ where
  toFun x := Complex.exp (K v x) * f x
  smooth' := (K v).contDiff.cexp.mul f.smooth'
  decay' k j := ⟨_,product_jet (K v).contDiff.cexp f k j
    (by positivity : 0 ≤ (1 + ‖K‖)^j * (1 + ‖v‖^j)) (exp_bound h v j)⟩

lemma shift_bound (h : Pure K) (f : SchwartzMap P ℂ) (k j : ℕ) (v : H) :
    sn k j (shift h f v) ≤ (1 + ‖K‖)^j * budget f k j * (1 + ‖v‖^j) := by
  rw [mul_right_comm]
  apply SchwartzMap.seminorm_le_bound ℂ _ _ _
    (mul_nonneg (by positivity) (budget_nonneg _ _ _))
  exact product_jet (K v).contDiff.cexp f k j (by positivity) (exp_bound h v j)

def difference (K : H →L[ℝ] Form P) (v : H) (p : P) := Complex.exp (K v p) - 1
lemma diff_bound (h : Pure K) {v : H} (hv : ‖K v‖ ≤ 1) (i : ℕ) (p : P) :
    ‖iteratedFDeriv ℝ i (difference K v) p‖ ≤ 4 * ‖K v‖ * (1 + ‖p‖) := by
  cases i with
  | zero =>
    rw [norm_iteratedFDeriv_zero,difference]
    have he := exp_diff (K v p) 0
    rw [Complex.exp_zero,norm_one,sub_zero,norm_exp h] at he
    exact he.trans (by nlinarith [(K v).le_opNorm p,norm_nonneg (K v)])
  | succ n =>
    have he : fderiv ℝ (difference K v) = fderiv ℝ (fun p => Complex.exp (K v p)) :=
      funext fun _ => fderiv_sub_const _
    rw [← norm_iteratedFDeriv_fderiv,he,norm_iteratedFDeriv_fderiv]
    apply (exp_jet _ _ _).trans
    rw [norm_exp h,one_mul,pow_succ]
    have hs := mul_le_of_le_one_left (norm_nonneg (K v)) (pow_le_one₀ (n := n) (norm_nonneg _) hv)
    exact hs.trans (by nlinarith [norm_nonneg (K v),mul_nonneg (norm_nonneg (K v)) (norm_nonneg p)])

lemma shift_sub (h : Pure K) (f : SchwartzMap P ℂ) (k j : ℕ) (u v : H)
    (hv : ‖K (v-u)‖ ≤ 1) :
    sn k j (shift h f v - shift h f u) ≤ 4 * ‖K (v-u)‖ * budget (shift h f u) k j := by
  apply SchwartzMap.seminorm_le_bound ℂ _ _ _
    (mul_nonneg (by positivity) (budget_nonneg _ _ _))
  have he : ⇑(shift h f v - shift h f u) =
      fun p => difference K (v-u) p * shift h f u p := by
    funext p
    change Complex.exp (K v p) * f p - Complex.exp (K u p) * f p =
      (Complex.exp (K (v-u) p) - 1) * (Complex.exp (K u p) * f p)
    rw [map_sub,sub_apply]
    rw [sub_mul,one_mul,← mul_assoc,← Complex.exp_add,sub_add_cancel]
  rw [he]
  exact product_jet ((K (v-u)).contDiff.cexp.sub contDiff_const) _ _ _ (by positivity)
    (fun i _ => diff_bound h hv i)

theorem shift_continuous (h : Pure K) (f : SchwartzMap P ℂ) : Continuous (shift h f) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  apply ((schwartz_withSeminorms ℂ P ℂ).tendsto_nhds _ _).mpr
  rintro ⟨k,j⟩ ε hε
  have ht : Tendsto (fun v => ‖K (v-u)‖) (𝓝 u) (𝓝 0) := by
    simpa using! (K.continuous.comp
      (continuous_id.sub (continuous_const (y := u)))).norm.tendsto u
  have ht' : Tendsto (fun v => 4 * ‖K (v-u)‖ * budget (shift h f u) k j) (𝓝 u) (𝓝 0) := by
    simpa using! ((ht.const_mul 4).mul_const (budget (shift h f u) k j))
  filter_upwards [ht.eventually (ge_mem_nhds zero_lt_one),
    ht'.eventually (gt_mem_nhds hε)] with v hv he
  exact (shift_sub h f k j u v hv).trans_lt he

variable [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]

theorem summable (h : Pure K) (φ : SchwartzMap H ℂ) (f : SchwartzMap P ℂ)
    (μ : Measure H) [μ.IsAddHaarMeasure] :
    SummableTests μ (fun v => φ v • shift h f v) := by
  have hc := φ.continuous.smul (shift_continuous h f)
  refine ⟨hc,fun k j => ?_⟩
  let B := (1 + ‖K‖)^j * budget f k j
  have h₁ := (φ.integrable (μ := μ)).norm
  have h₂ := SchwartzMap.integrable_pow_mul μ φ j
  apply ((h₁.add h₂).const_mul B).mono' ((sn_cont k j).comp hc).aestronglyMeasurable
  filter_upwards with v
  rw [Function.comp_apply,Real.norm_of_nonneg (apply_nonneg _ _)]
  change sn k j (φ v • shift h f v) ≤ _
  rw [map_smul_eq_mul]
  apply (mul_le_mul_of_nonneg_left (shift_bound h f k j v) (norm_nonneg _)).trans
  simp only [Pi.add_apply,B]
  exact le_of_eq (by ring)

theorem growth (g : SchwartzMap P ℂ) : Function.HasTemperateGrowth g := by
  refine ⟨g.smooth',fun j => ⟨0,SchwartzMap.seminorm ℂ 0 j g,fun x => ?_⟩⟩
  simpa using! SchwartzMap.le_seminorm ℂ 0 j g x

def product (f g : SchwartzMap P ℂ) : SchwartzMap P ℂ :=
  SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℂ) (growth g) f

lemma product_apply (f g : SchwartzMap P ℂ) (x : P) : product f g x = f x * g x := rfl

lemma product_comm (f g : SchwartzMap P ℂ) : product f g = product g f := by
  apply SchwartzMap.ext
  intro p
  exact mul_comm _ _

open Profile
abbrev Test := SchwartzMap Four ℂ

def translate (v : H4) (f : Test) := shift (K := waves coords) (waves_re coords) f v

theorem translate_apply (v : H4) (f : Test) (p : Four) :
    translate v f p = character (dual v) p * f p := by
  change Complex.exp (waves coords v p) * f p = _
  rw [← phase,waves_apply]
  rfl

def hat (g : Test) := FourierTransform.fourierCLE ℂ (SchwartzMap _ ℂ)
  (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ coords.symm g)

lemma inversion (g : Test) (p : Four) :
    (∫ v : H4, character (dual v) p * hat g v) = g p := by
  have he := (FourierTransform.fourierCLE ℂ (SchwartzMap _ ℂ)).symm_apply_apply
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ coords.symm g)
  change (FourierTransform.fourierCLE ℂ (SchwartzMap _ ℂ)).symm (hat g) = _ at he
  have he' := congrArg (fun f : SchwartzMap H4 ℂ => f (coords p)) he
  rw [FourierTransform.fourierCLE_symm_apply,SchwartzMap.fourierInv_coe,Real.fourierInv_eq'] at he'
  simp only [← phase]
  exact he'

theorem reconstruct (f g : Test) :
    (summable (K := waves coords) (waves_re coords) (hat g) f volume).test = product f g := by
  apply SchwartzMap.ext
  intro p
  change (∫ v : H4, (hat g v • translate v f) p) = f p * g p
  rw [← inversion g p,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with v
  rw [smul_apply,translate_apply,smul_eq_mul]
  ring

theorem expand (D : Test →L[ℂ] ℂ) (f g : Test) :
    D (product f g) = ∫ v : H4, hat g v * D (translate v f) := by
  rw [← reconstruct,SchwartzIntegral.interchange]
  apply integral_congr_ae
  filter_upwards with v
  rw [_root_.map_smul,smul_eq_mul]
  rfl

end TensorWightman.QFT.Modulation
end
end

section
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal
noncomputable section
namespace TensorWightman.QFT
open Profile
open Modulation (Test product translate hat)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {P : PVM E} {A : Action E}

/-- A real translation by q modulates a momentum test by exp(i q·p).
No spectral support or multiplication property is assumed here. -/
def Intertwines (A : Action E) (D : Test →L[ℂ] E) : Prop :=
  ∀ (q : Four) (f k : Test), (∀ p, k p = character q p * f p) → D k = A.T q (D f)

namespace PVM.Family
variable (F : Family P)

lemma rect_int (v : E) (i : F.base) {S : Set Four} (hS : MeasurableSet S) :
    Integrable (F.ψ v) (F.measure.restrict (F.rect i S)) := by
  have : IsFiniteMeasure (F.measure.restrict (F.rect i S)) :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
        exact lt_top_iff_ne_top.mpr (rect_lt i hS)⟩
  exact ((Lp.memLp (F.U v)).restrict _).integrable (by norm_num)

lemma mult_eq {M : E →L[ℂ] E} {g : Test}
    (hM : ∀ v, ∀ᵐ x ∂F.measure, F.ψ (M v) x = g (F.momentum x) * F.ψ v x)
    (v : E) (i : F.base) {S : Set Four} (hS : MeasurableSet S) :
    ⟪P.P S i.val,M v⟫_ℂ =
      ∫ x in F.rect i S, g (F.momentum x) * F.ψ v x ∂F.measure := by
  rw [F.eval_test i hS]
  exact integral_congr_ae (ae_restrict_of_ae (hM v))

lemma char_meas : Measurable (fun x : Four × H4 => character (dual x.2) x.1) := by
  simp only [← phase]
  have ha : Continuous (fun x : Four × H4 => mode x.2 (coords x.1)) := by
    unfold mode
    exact Continuous.cexp (Continuous.mul (Complex.continuous_ofReal.comp
      (continuous_const.mul (continuous_snd.inner (coords.continuous.comp continuous_fst))))
        continuous_const)
  exact ha.measurable

lemma averaged {Y : Type} [MeasurableSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]
    {m : Y → Four} (hm : Measurable m) {w : Y → ℂ} (hw : Measurable w)
    (hw' : Integrable w μ) (g : Test) :
    (∫ x, g (m x) * w x ∂μ) =
    ∫ a : H4, hat g a * ∫ x, character (dual a) (m x) * w x ∂μ := by
  let B (x : Y) (a : H4) :=
    character (dual a) (m x) * hat g a * w x
  have hc : Measurable (fun y : Y × H4 => character (dual y.2) (m y.1)) := by
    have hd : Measurable (fun y : Y × H4 => (m y.1,y.2)) :=
      (hm.comp measurable_fst).prodMk measurable_snd
    have hh := char_meas.comp hd
    simp only [Function.comp_def] at hh
    exact hh
  have hi : Integrable (uncurry B) (μ.prod volume) := by
    apply ((hw').norm.mul_prod ((hat g).integrable (μ := volume)).norm).mono'
    · exact ((hc.mul ((hat g).continuous.measurable.comp measurable_snd)).mul
        ((hw).comp measurable_fst)).aestronglyMeasurable
    · filter_upwards with y
      change ‖character (dual y.2) (m y.1) * hat g y.2 * w y.1‖ ≤
        ‖w y.1‖ * ‖hat g y.2‖
      rw [norm_mul,norm_mul,char_norm,one_mul,mul_comm]
  calc
    _ = ∫ x, ∫ a : H4, B x a ∂volume ∂μ := by
      apply integral_congr_ae
      filter_upwards with x
      rw [← Modulation.inversion g (m x),← integral_mul_const]
    _ = _ := by
      rw [integral_integral_swap hi]
      apply integral_congr_ae
      filter_upwards with a
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      simp only [B]
      ring

lemma mixed_integral (v : E) (g : Test) (i : F.base) {S : Set Four} (hS : MeasurableSet S) :
    ∫ x in F.rect i S, g (F.momentum x) * F.ψ v x ∂F.measure =
    ∫ w : H4, hat g w * ∫ x in F.rect i S,
      character (dual w) (F.momentum x) * F.ψ v x ∂F.measure := by
  let μ := F.measure.restrict (F.rect i S)
  have : IsFiniteMeasure μ := by
    constructor
    rw [show μ = _ from rfl,Measure.restrict_apply MeasurableSet.univ,univ_inter]
    exact lt_top_iff_ne_top.mpr (rect_lt i hS)
  exact averaged F.measurable (F.measurable_ψ v) (F.rect_int v i hS) g

variable {D : Test →L[ℂ] E}

lemma ket_expand (h : A.Represents P.μ) (hd : Intertwines A D)
    (f g : Test) (i : F.base) {S : Set Four} (hS : MeasurableSet S) :
    ⟪P.P S i.val,D (product f g)⟫_ℂ =
    ∫ x in F.rect i S, g (F.momentum x) * F.ψ (D f) x ∂F.measure := by
  let u := P.P S i.val
  have he := Modulation.expand ((innerSL ℂ u).comp D) f g
  change ⟪P.P S i.val,D (product f g)⟫_ℂ =
    ∫ v : H4, hat g v * ⟪P.P S i.val,D (Modulation.translate v f)⟫_ℂ at he
  rw [he,F.mixed_integral _ _ i hS]
  apply integral_congr_ae
  filter_upwards with v
  rw [hd _ f _ (Modulation.translate_apply v f),F.eval_test i hS]
  exact congrArg _ (integral_congr_ae (ae_restrict_of_ae (F.translate h (dual v) (D f))))

/-- Multiplication on an arbitrary test, without assuming that a field
already has a momentum-space amplitude. -/
theorem multiply (h : A.Represents P.μ) (hd : Intertwines A D) (f g : Test) :
    ∀ᵐ x ∂F.measure, F.ψ (D (product f g)) x = g (F.momentum x) * F.ψ (D f) x := by
  have hb (x : F.X) : ‖g (F.momentum x)‖ ≤ SchwartzMap.seminorm ℂ 0 0 g := by
    simpa using! SchwartzMap.le_seminorm ℂ 0 0 g (F.momentum x)
  obtain ⟨M,hM⟩ := F.exists_mult (fun x => g (F.momentum x))
    (g.continuous.measurable.comp F.measurable) hb
  have he : D (product f g) - M (D f) = 0 := by
    apply F.ket_total
    rintro ⟨i,S,hS⟩
    change ⟪P.P S i.val,D (product f g) - M (D f)⟫_ℂ = 0
    rw [inner_sub_right,sub_eq_zero,F.ket_expand h hd f g i hS,F.mult_eq hM _ i hS]
  rw [sub_eq_zero.mp he]
  exact hM (D f)

lemma psi_zero : F.ψ 0 =ᵐ[F.measure] (fun _ => 0) := by
  unfold ψ
  rw [map_zero]
  exact Lp.coeFn_zero _ _ _

end PVM.Family

def cone := {p : Four | future p}

lemma closed_cone : IsClosed cone := by
  have hc : Continuous (fun q : Four => mink q q) := by unfold mink Pairing.dot; fun_prop
  change IsClosed ({q : Four | 0 ≤ q.1} ∩ {q : Four | 0 ≤ mink q q})
  exact (isClosed_le continuous_const continuous_fst).inter (isClosed_le continuous_const hc)

lemma norm_le_time {p : Four} (hp : p ∈ cone) : ‖p‖ ≤ p.1 := by
  obtain ⟨ht,hs⟩ := hp
  rw [mink,Pairing.dot] at hs
  simp only [Prod.norm_def,max_le_iff,Real.norm_eq_abs,abs_le]
  refine ⟨⟨?_,le_rfl⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
    nlinarith [sq_nonneg p.2.1,sq_nonneg p.2.2.1,sq_nonneg p.2.2.2]

lemma heat_interior {t : ℝ} (ht : 0 < t) (u : Space3) :
    Intervals.exponent t u ∈ Residual.interior cone := by
  refine ⟨t,ht,fun p hp => ?_⟩
  rw [Intervals.exponent_re]
  exact neg_le_neg (mul_le_mul_of_nonneg_left (norm_le_time hp) ht.le)

def heat : Test := Residual.packet cone (Intervals.exponent 1 0)

lemma heat_value {p : Four} (hp : p ∈ cone) : heat p = ↑(Real.exp (-p.1)) := by
  rw [heat,(Residual.packet_near (heat_interior zero_lt_one 0) hp).eq_of_nhds]
  change Complex.exp (↑(-(1*p.1)) + Complex.I * ↑(Pairing.dot p.2 0)) = _
  simp [Pairing.dot]

namespace PVM

def Positive (P : PVM E) : Prop := P.P coneᶜ = 0

namespace Family
variable (F : Family P) {D : Test →L[ℂ] E}

def amplitude (D : Test →L[ℂ] E) (x : F.X) :=
  (Real.exp (F.energy x) : ℂ) * F.ψ (D heat) x

/-- Extract a single measurable amplitude via a unit heat insertion.
Each identity is almost everywhere for a given test. The amplitude
itself is independent of the test. -/
theorem value (h : A.Represents P.μ) (hp : P.Positive) (hd : Intertwines A D) (f : Test) :
    ∀ᵐ x ∂F.measure, F.ψ (D f) x = f (F.momentum x) * F.amplitude D x := by
  filter_upwards [F.supported closed_cone.measurableSet hp,F.multiply h hd f heat,
    F.multiply h hd heat f] with x hx h₁ h₂
  rw [Modulation.product_comm, h₂,heat_value hx] at h₁
  rw [amplitude,mul_left_comm,h₁,← mul_assoc,energy,← Complex.ofReal_mul,← Real.exp_add,
    add_neg_cancel,Real.exp_zero,Complex.ofReal_one,one_mul]

end Family
end PVM
end TensorWightman.QFT
end
end

section
open Set Filter Topology Metric MeasureTheory
open scoped Real NNReal
noncomputable section
namespace TensorWightman.QFT.Joint
open Residual
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {A : Set P} {L K : Form P}

abbrev Functional (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] :=
  SchwartzMap P ℂ →L[ℂ] ℂ

def multR (K : Form P) : SchwartzMap P ℂ →L[ℝ] SchwartzMap P ℂ :=
  SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℂ) K.hasTemperateGrowth

def mult (K : Form P) : SchwartzMap P ℂ →L[ℂ] SchwartzMap P ℂ where
  toFun := multR K
  map_add' := (multR K).map_add
  map_smul' := by
    intro a f
    apply SchwartzMap.ext
    intro p
    change (a * f p) * K p = a * (f p * K p)
    exact mul_assoc _ _ _
  cont := (multR K).continuous

lemma mult_apply (K : Form P) (f : SchwartzMap P ℂ) (p : P) :
    mult K f p = f p * K p := rfl

def partialD (K : Form P) (W : Functional P) : Functional P := W.comp (mult K)

open Complex SchwartzIntegral
section Cauchy

variable {G : ℂ → SchwartzMap P ℂ} {c : ℂ} {r : ℝ}

def dcontour (G : ℂ → SchwartzMap P ℂ) (c : ℂ) (r t : ℝ) :=
  deriv (circleMap c r) t • (circleMap c r t - c) ^ (-2 : ℤ) • G (circleMap c r t)

lemma dcontour_sum (hc : ContinuousOn G (closedBall c r)) (hr : 0 < r) :
    SummableTests (volume.restrict (Ioc (0:ℝ) (2*π))) (dcontour G c r) := by
  have h : Continuous (dcontour G c r) := by
    have h₁ := contour_cont hc (mem_ball_self hr)
    have h₂ : Continuous (fun t => (circleMap c r t - c)⁻¹) :=
      ((continuous_circleMap c r).sub continuous_const).inv₀
        (fun _ => sub_ne_zero.mpr (circleMap_ne_center hr.ne'))
    have he : dcontour G c r =
        fun t => (circleMap c r t - c)⁻¹ • contour G c r c t := by
      funext t
      rw [dcontour,contour,zpow_neg,zpow_two,mul_inv,← smul_smul,
        smul_comm (deriv (circleMap c r) t)]
    rw [he]
    exact h₂.smul h₁
  exact ⟨h,fun k j => (((sn_cont k j).comp h).continuousOn.integrableOn_Icc).mono_set
    Ioc_subset_Icc_self⟩

theorem weak_deriv (W : Functional P) (hc : ContinuousOn G (closedBall c r)) (hr : 0 < r)
    (hw : DiffContOnCl ℂ (fun z => W (G z)) (ball c r))
    (hd : ∀ p : P, DiffContOnCl ℂ (fun z => G z p) (ball c r))
    (D : SchwartzMap P ℂ) (hd' : ∀ p, deriv (fun z => G z p) c = D p) :
    deriv (fun z => W (G z)) c = W D := by
  have deriv_eq_smul_circleIntegral {f : ℂ → ℂ} (hr : 0 < r)
      (h : DiffContOnCl ℂ f (ball c r)) :
      deriv f c = (2 * π * I : ℂ)⁻¹ • ∮ z in C(c, r), (z - c) ^ (-2 : ℤ) • f z := by
    have he := DiffContOnCl.deriv_eq_smul_circleIntegral hr h
    simp only [one_div, pow_two] at he
    simp only [zpow_neg, zpow_two, he, inv_smul_smul₀ (by simp [Real.pi_ne_zero] : (2 * π * I : ℂ) ≠ 0)]
  have h := dcontour_sum hc hr
  have he : (2 * π * I : ℂ)⁻¹ • h.test = D := by
    apply SchwartzMap.ext
    intro p
    rw [smul_apply,← hd' p,deriv_eq_smul_circleIntegral hr (hd p)]
    change (2 * π * I : ℂ)⁻¹ • (∫ t in Ioc (0:ℝ) (2*π), dcontour G c r t p) = _
    rw [circleIntegral,intervalIntegral.integral_of_le (by positivity)]
    simp only [dcontour,smul_apply]
  rw [deriv_eq_smul_circleIntegral hr hw,← he,_root_.map_smul,interchange h W]
  rw [circleIntegral,intervalIntegral.integral_of_le (by positivity)]
  simp only [dcontour,_root_.map_smul]
end Cauchy

variable [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P] {z : ℂ}

lemma point_deriv (hz : z ∈ domain A L K) (p : P) :
    HasDerivAt (fun w => packet A (line L K w) p)
      (mult K (packet A (line L K z)) p) z := by
  rw [mult_apply,packet_apply hz,real_smul,mul_assoc]
  have hd : HasDerivAt (fun w => line L K w p) (K p) z := by
    simpa only [one_mul,smul_eq_mul] using!
      (((hasDerivAt_id' z).mul_const (K p)).const_add (L p))
  apply (hd.cexp.const_mul _).congr_of_eventuallyEq
  filter_upwards [(domain_open A L K).mem_nhds hz] with w hw
  rw [packet_apply hw,real_smul]

lemma line_diff (W : Functional P) {r : ℝ} (hr : 0 < r)
    (hu : closedBall z r ⊆ domain A L K) :
    DiffContOnCl ℂ (fun w => W (packet A (line L K w))) (ball z r) := by
  apply DifferentiableOn.diffContOnCl
  rw [closure_ball z hr.ne']
  exact (line_analytic W).differentiableOn.mono hu

theorem line_deriv (W : Functional P) (hz : z ∈ domain A L K) :
    deriv (fun w => W (packet A (line L K w))) z = partialD K W (packet A (line L K z)) := by
  obtain ⟨r,hr,hu⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((domain_open A L K).mem_nhds hz)
  refine weak_deriv W ?_ hr (line_diff W hr hu) ?_ (mult K (packet A (line L K z)))
    (fun p => (point_deriv hz p).deriv)
  · exact fun w hw => ((packet_cont (hu hw)).comp
      (line_cont L K).continuousAt).continuousWithinAt
  · intro p
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball z hr.ne']
    exact fun w hw => (point_deriv (hu hw) p).differentiableAt.differentiableWithinAt

/-- A bound for one derivative in any direction. -/
theorem partial_bound (W : Functional P) {M r : ℝ} (hr : 0 < r)
    (hu : closedBall L r ⊆ Residual.interior A)
    (hb : ∀ u ∈ closedBall L r, ‖W (packet A u)‖ ≤ M) (K : Form P) :
    ‖partialD K W (packet A L)‖ ≤ (M/r) * ‖K‖ := by
  by_cases hk : K = 0
  · have hz : mult K (packet A L) = 0 := by
      apply SchwartzMap.ext
      intro p
      simp [mult_apply,hk]
    change ‖W (mult K (packet A L))‖ ≤ _
    rw [hz]
    simp [hk]
  have hk' := norm_pos_iff.mpr hk
  have hr' := div_pos hr hk'
  have h₁ : MapsTo (line L K) (closedBall 0 (r/‖K‖)) (closedBall L r) := by
    intro z hz
    rw [mem_closedBall,dist_zero_right,le_div_iff₀ hk'] at hz
    rw [mem_closedBall,dist_eq_norm,line,add_sub_cancel_left,_root_.norm_smul z K]
    exact hz
  have h₂ : closedBall 0 (r/‖K‖) ⊆ domain A L K := fun z hz => hu (h₁ hz)
  have h₃ := norm_deriv_le_of_forall_mem_sphere_norm_le hr' (line_diff W hr' h₂)
    (fun z hz => hb _ (h₁ (sphere_subset_closedBall hz)))
  rw [line_deriv W (h₂ (mem_closedBall_self hr'.le)),line,_root_.zero_smul ℂ K,add_zero] at h₃
  rwa [div_div_eq_mul_div,mul_div_right_comm] at h₃

end TensorWightman.QFT.Joint
end
end

section
open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace
namespace TensorWightman
open Flux Polarization Profile
noncomputable section

namespace KL

/-- Convert a physical momentum to its four covariant components. -/
def lower (q : Four) : Momentum := ![q.1, -q.2.1, -q.2.2.1, -q.2.2.2]

end KL
end
end TensorWightman
end

section
open MeasureTheory Set Filter Topology
open scoped Real InnerProductSpace ENNReal
noncomputable section
namespace TensorWightman.QFT.Source
open Profile Flux Polarization
open Modulation (Test product)

def component (a : Ix) : Residual.Form Four :=
  LinearMap.toContinuousLinearMap {
    toFun := fun p => ↑(KL.lower p a)
    map_add' := by intro u v; fin_cases a <;> simp [KL.lower] <;> ring
    map_smul' := by
      intro r u
      fin_cases a <;> simp [KL.lower,Complex.real_smul] }

def times (a : Ix) (f : Test) := Joint.mult (component a) f

lemma times_apply (a : Ix) (f : Test) (p : Four) :
    times a f p = f p * ↑(KL.lower p a) := rfl

end TensorWightman.QFT.Source
end
end

section
open MeasureTheory Set Filter Topology
open scoped Real InnerProductSpace ENNReal
noncomputable section
namespace TensorWightman.QFT
open Profile
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

structure Spectral (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] where
  A : Action E
  P : PVM E
  coefficients : A.Represents P.μ
  positive : P.Positive
  o : Vacuum.State E
  invariant : ∀ q, A.T q o.Ω = o.Ω
  unique : ∀ u, (∀ q, A.T q u = u) → ∃ c : ℂ, c • o.Ω = u

end TensorWightman.QFT
end
end

section
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal
noncomputable section
namespace TensorWightman.QFT.Last
open Profile
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def pos : Four ≃L[ℝ] H4 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => WithLp.toLp 2 ![p.2.1,p.2.2.1,p.2.2.2,p.1]
      invFun := fun v => (v 3,v 0,v 1,v 2)
      left_inv := fun _ => rfl
      right_inv := by intro v; ext i; fin_cases i <;> rfl
      map_add' := by intro x y; ext i; fin_cases i <;> rfl
      map_smul' := by intro r x; ext i; fin_cases i <;> rfl }

def mom : H4 ≃L[ℝ] Four :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => (v 3,-v 0,-v 1,-v 2)
      invFun := fun p => WithLp.toLp 2 ![-p.2.1,-p.2.2.1,-p.2.2.2,p.1]
      left_inv := by intro v; ext i; fin_cases i <;> simp
      right_inv := by intro p; simp
      map_add' := by intro x y; simp [add_comm]
      map_smul' := by intro r x; simp }

def spatial (q : H4) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![q 0,q 1,q 2]
def futureSet := {q : H4 | ‖spatial q‖ ≤ q 3}
def square (q : H4) : ℝ := (q 3)^2 - ‖spatial q‖^2

lemma magnitude (q : H4) :
    ‖spatial q‖^2 = q 0 * q 0 + q 1 * q 1 + q 2 * q 2 := by
  rw [← real_inner_self_eq_norm_sq,PiLp.inner_apply]
  simp [Fin.sum_univ_three,spatial,pow_two]

lemma pairing (q : Four) (p : H4) : ⟪p,pos q⟫_ℝ = mink q (mom p) := by
  change ⟪p, (WithLp.toLp 2 ![q.2.1,q.2.2.1,q.2.2.2,q.1] : H4)⟫_ℝ =
    mink q (p 3,-p 0,-p 1,-p 2)
  simp [PiLp.inner_apply,Fin.sum_univ_four,mink,Pairing.dot]
  ring

lemma square_pos (p : Four) : square (pos p) = mink p p := by
  rw [square,magnitude]
  change p.1^2 - (p.2.1 * p.2.1 + p.2.2.1 * p.2.2.1 + p.2.2.2 * p.2.2.2) = _
  rw [mink,pow_two]
  rfl

lemma square_mom (p : H4) : square p = mink (mom p) (mom p) := by
  rw [square,magnitude]
  change _ = mink (p 3,-p 0,-p 1,-p 2) (p 3,-p 0,-p 1,-p 2)
  simp [mink,Pairing.dot,pow_two]

lemma mem_future (p : H4) : p ∈ futureSet ↔ 0 ≤ p 3 ∧ 0 ≤ square p := by
  rw [square]
  change ‖spatial p‖ ≤ p 3 ↔ _
  constructor
  · intro h
    exact ⟨(norm_nonneg _).trans h,sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) h 2)⟩
  · intro h
    nlinarith [norm_nonneg (spatial p)]

lemma pos_future (p : Four) : pos p ∈ futureSet ↔ future p := by
  rw [mem_future,square_pos]
  rfl

lemma mom_future (p : H4) : future (mom p) ↔ p ∈ futureSet := by
  rw [mem_future,square_mom]
  rfl

abbrev Endom := H4 →L[ℝ] H4
abbrev Proper := {g : Endomˣ // LinearMap.det g.val.toLinearMap = 1 ∧
    (∀ x, square (g.val x) = square x) ∧ (∀ x, g.val x ∈ futureSet ↔ x ∈ futureSet)}

def out (g : Endom) : Four →L[ℝ] Four :=
  pos.symm.toContinuousLinearMap.comp (g.comp pos.toContinuousLinearMap)
def into (g : Four →L[ℝ] Four) : Endom :=
  pos.toContinuousLinearMap.comp (g.comp pos.symm.toContinuousLinearMap)

lemma out_apply (g : Endom) (p : Four) : out g p = pos.symm (g (pos p)) := rfl
lemma into_apply (g : Four →L[ℝ] Four) (p : H4) : into g p = pos (g (pos.symm p)) := rfl
lemma out_into (g : Four →L[ℝ] Four) : out (into g) = g := by
  apply ContinuousLinearMap.ext; intro p
  rw [out_apply,into_apply,pos.symm_apply_apply,pos.symm_apply_apply]
lemma into_out (g : Endom) : into (out g) = g := by
  apply ContinuousLinearMap.ext; intro p
  rw [into_apply,out_apply,pos.apply_symm_apply,pos.apply_symm_apply]

lemma out_mul (g f : Endom) : out (g*f) = (out g).comp (out f) := by
  apply ContinuousLinearMap.ext; intro p
  rw [ContinuousLinearMap.comp_apply,out_apply,out_apply,out_apply,mul_apply_eq_comp,
    pos.apply_symm_apply]

lemma out_id : out 1 = ContinuousLinearMap.id ℝ _ := by
  apply ContinuousLinearMap.ext; intro p
  simp [out_apply]

lemma quadratic (g : Proper) (p : Four) :
    mink (out g.val.val p) (out g.val.val p) = mink p p := by
  rw [← square_pos,← square_pos,out_apply,pos.apply_symm_apply,g.property.2.1]

lemma polarize (p q : Four) :
    mink (p+q) (p+q) = mink p p + 2 * mink p q + mink q q := by
  simp only [mink,Prod.fst_add,Prod.snd_add,Pairing.dot]
  ring

def lorentz (g : Proper) : Lorentz where
  toCLM := out g.val.val
  invCLM := out (↑g.val⁻¹)
  left := by
    intro p
    change (out (↑g.val⁻¹)).comp (out g.val.val) p = p
    rw [← out_mul,Units.inv_mul,out_id]
    rfl
  right := by
    intro p
    change (out g.val.val).comp (out (↑g.val⁻¹)) p = p
    rw [← out_mul,Units.mul_inv,out_id]
    rfl
  det := (LinearMap.det_conj g.val.val.toLinearMap pos.symm.toLinearEquiv).trans g.property.1
  metric := by
    intro p q
    have h := quadratic g (p+q)
    rw [map_add,polarize,quadratic,quadratic,polarize] at h
    linarith
  cone := by
    intro p
    rw [← pos_future,← pos_future,out_apply,pos.apply_symm_apply,g.property.2.2]

def unit (L : Lorentz) : Endomˣ where
  val := into L.toCLM
  inv := into L.invCLM
  val_inv := by
    apply ContinuousLinearMap.ext; intro p
    rw [mul_apply_eq_comp,into_apply,into_apply,pos.symm_apply_apply,L.right _,
      pos.apply_symm_apply]
    rfl
  inv_val := by
    apply ContinuousLinearMap.ext; intro p
    rw [mul_apply_eq_comp,into_apply,into_apply,pos.symm_apply_apply,L.left _,
      pos.apply_symm_apply]
    rfl

def proper (L : Lorentz) : Proper :=
  ⟨unit L,(LinearMap.det_conj L.toCLM.toLinearMap pos.toLinearEquiv).trans L.det,
    fun p => by
      obtain ⟨x,rfl⟩ := pos.surjective p
      change square (into L.toCLM (pos x)) = _
      rw [into_apply,pos.symm_apply_apply,square_pos,L.metric,square_pos],
    fun p => by
      obtain ⟨x,rfl⟩ := pos.surjective p
      change into L.toCLM (pos x) ∈ futureSet ↔ _
      rw [into_apply,pos.symm_apply_apply,pos_future,L.cone,pos_future]⟩

end TensorWightman.QFT.Last
end
end

section
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal
noncomputable section
namespace TensorWightman.QFT.Last
open Profile
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

structure Motion (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  G : Type
  [mul : Mul G]
  coordinates : G ≃ Proper × H4
  pureTranslation : H4 → G
  onStates : G → E →L[ℂ] E
  composition : ∀ g h, onStates (g*h) = (onStates g).comp (onStates h)
  unitary : ∀ g v, ‖onStates g v‖ = ‖v‖
  productCoordinates : ∀ g h,
    (coordinates (g*h)).1.val = (coordinates g).1.val * (coordinates h).1.val ∧
    (coordinates (g*h)).2 = (coordinates g).1.val.val (coordinates h).2 + (coordinates g).2
  translationCoordinates : ∀ x, (coordinates (pureTranslation x)).1.val = 1 ∧
    (coordinates (pureTranslation x)).2 = x

attribute [instance] Motion.mul

def Motion.action (M : Motion E) : Action E where
  G := M.G
  linear := fun g => lorentz (M.coordinates g).1
  shift := fun g => pos.symm (M.coordinates g).2
  full := by
    intro L
    obtain ⟨g,hg⟩ := M.coordinates.surjective (proper L,0)
    exact ⟨g,by rw [hg]; exact out_into _⟩
  faithful := by
    intro g h hl hs
    apply M.coordinates.injective
    apply Prod.ext _ (pos.symm.injective hs)
    apply Subtype.ext
    apply Units.ext
    change out (M.coordinates g).1.val.val = out (M.coordinates h).1.val.val at hl
    simpa only [into_out] using! congrArg into hl
  trans := fun q => M.pureTranslation (pos q)
  lin_trans := by
    intro q
    change out (M.coordinates _).1.val.val = _
    rw [(M.translationCoordinates _).1]
    exact out_id
  shift_trans := by
    intro q
    rw [(M.translationCoordinates _).2,pos.symm_apply_apply]
  lin_prod := by
    intro g h
    change out (M.coordinates _).1.val.val = _
    rw [(M.productCoordinates g h).1]
    exact out_mul _ _
  shift_prod := by
    intro g h
    rw [(M.productCoordinates g h).2,map_add]
    simp only [lorentz,out_apply,pos.apply_symm_apply]
  U := M.onStates
  unitary := M.unitary
  product := M.composition

structure Joint (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] where
  projection : Set H4 → E →L[ℂ] E
  empty : projection ∅ = 0
  univ : projection Set.univ = ContinuousLinearMap.id ℂ E
  intersection : ∀ S T, MeasurableSet S → MeasurableSet T →
    (projection S).comp (projection T) = projection (S ∩ T)
  selfAdjoint : ∀ S, MeasurableSet S → ContinuousLinearMap.adjoint (projection S) = projection S
  countablyAdditive : ∀ R : ℕ → Set H4, (∀ i, MeasurableSet (R i)) →
    Pairwise (fun i j => Disjoint (R i) (R j)) → ∀ u,
      HasSum (fun i => projection (R i) u) (projection (⋃ i, R i) u)
  diagonal : E → Measure H4
  finite : ∀ u, IsFiniteMeasure (diagonal u)
  diagonalIdentity : ∀ S, MeasurableSet S → ∀ u,
    ((diagonal u S).toReal : ℂ) = ⟪u,projection S u⟫_ℂ
attribute [instance] Joint.finite

def Joint.pvm (J : Joint E) : PVM E where
  P := fun S => J.projection (mom ⁻¹' S)
  empty := J.empty
  univ := J.univ
  inter := fun _ _ h k => J.intersection _ _ (mom.continuous.measurable h)
    (mom.continuous.measurable k)
  adjoint := fun _ h => J.selfAdjoint _ (mom.continuous.measurable h)
  additive := by
    intro R h hr v
    rw [preimage_iUnion]
    exact J.countablyAdditive (fun i => mom ⁻¹' R i) (fun i => mom.continuous.measurable (h i))
      (fun _ _ k => Disjoint.preimage mom (hr k)) v
  μ := fun u => (J.diagonal u).map mom
  finite := by intro u; infer_instance
  diag := by
    intro S h u
    rw [Measure.map_apply mom.continuous.measurable h]
    exact J.diagonalIdentity _ (mom.continuous.measurable h) u

def charFun (μ : Measure H4) (x : H4) : ℂ :=
  ∫ p, Complex.exp (⟪p,x⟫_ℝ * Complex.I) ∂μ

theorem fourier (μ : Measure H4) (q : Four) :
    coeff (μ.map mom) q = charFun μ (pos q) := by
  rw [coeff,integral_map mom.continuous.measurable.aemeasurable
    (continuous_character q).aestronglyMeasurable]
  simp only [character,charFun,pairing]

/-- W0 and the translation part of W2, after substitution of translation
compatibility. No Lorentz rule for the PVM is required. -/
structure Data (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] where
  M : Motion E
  J : Joint E
  o : Vacuum.State E
  spectralRepresentation : ∀ v x,
    charFun (J.diagonal v) x = ⟪v,M.onStates (M.pureTranslation x) v⟫_ℂ
  positiveEnergy : J.projection futureSetᶜ = 0
  uniqueVacuum : ∀ v, (∀ x, M.onStates (M.pureTranslation x) v = v) → ∃ c : ℂ, c • o.Ω = v
  vacuumInvariant : ∀ x, M.onStates (M.pureTranslation x) o.Ω = o.Ω

namespace Data
variable (d : Data E)

def spectral : Spectral E where
  A := d.M.action
  P := d.J.pvm
  coefficients := fun v q => (fourier _ q).trans (d.spectralRepresentation v (pos q))
  positive := by
    change d.J.projection (mom ⁻¹' coneᶜ) = _
    have h : mom ⁻¹' coneᶜ = futureSetᶜ := Set.ext fun p => not_congr (mom_future p)
    rw [h,d.positiveEnergy]
  o := d.o
  invariant := fun q => d.vacuumInvariant (pos q)
  unique := by
    intro v hv
    apply d.uniqueVacuum v
    intro x
    obtain ⟨q,rfl⟩ := pos.surjective x
    exact hv q

end Data
end TensorWightman.QFT.Last
end
end
