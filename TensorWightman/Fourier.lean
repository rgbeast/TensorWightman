module

public import TensorWightman.Carriers

@[expose] public section

open scoped ContDiff

/-! Fourier uniqueness, four-momentum, boosts and translation data. -/
section
open MeasureTheory Set Filter Topology
open scoped FourierTransform RealInnerProductSpace
namespace TensorWightman.Residual
open SchwartzIntegral Carriers
noncomputable section

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [MeasurableSpace P] [BorelSpace P]
  {A : Set P} {L : Form P} {W : SchwartzMap P ℂ →L[ℂ] ℂ}

section Coordinates
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ H] (e : P ≃L[ℝ] H)

def planeWave (v : H) : Form P :=
  LinearMap.toContinuousLinearMap {
    toFun := fun p => ((2 * Real.pi * ⟪v, e p⟫ : ℝ) : ℂ) * Complex.I
    map_add' := by
      intro x y
      simp [inner_add_right,mul_add,add_mul]
    map_smul' := by
      intro r x
      simp [real_inner_smul_right,Complex.real_smul]
      ring }

def waves : H →L[ℝ] Form P :=
  LinearMap.toContinuousLinearMap {
    toFun := planeWave e
    map_add' := by
      intro x y
      ext1 p
      change ((2 * Real.pi * ⟪x+y, e p⟫ : ℝ) : ℂ) * Complex.I =
        ((2 * Real.pi * ⟪x, e p⟫ : ℝ) : ℂ) * Complex.I +
        ((2 * Real.pi * ⟪y, e p⟫ : ℝ) : ℂ) * Complex.I
      simp [inner_add_left,mul_add,add_mul]
    map_smul' := by
      intro r x
      ext1 p
      change ((2 * Real.pi * ⟪r • x, e p⟫ : ℝ) : ℂ) * Complex.I =
        r • (((2 * Real.pi * ⟪x, e p⟫ : ℝ) : ℂ) * Complex.I)
      simp [real_inner_smul_left,Complex.real_smul]
      ring }

omit [MeasurableSpace P] [BorelSpace P] in
lemma waves_apply (v : H) (p : P) :
    waves e v p = ((2 * Real.pi * ⟪v,e p⟫ : ℝ) : ℂ) * Complex.I := rfl

omit [MeasurableSpace P] [BorelSpace P] in
lemma waves_re (v : H) (p : P) : (waves e v p).re = 0 := by
  simp [waves_apply]

/-- Removing the fixed damping costs nothing on a compact test. -/
def undamp (L : Form P) (f : SchwartzMap P ℂ) (hf : HasCompactSupport ⇑f) :
    SchwartzMap H ℂ where
  toFun v := f (e.symm v) * Complex.exp (-L (e.symm v))
  smooth' := (f.smooth'.comp e.symm.contDiff).mul (L.contDiff.comp e.symm.contDiff).neg.cexp
  decay' := by
    intro k j
    let g := fun v => f (e.symm v) * Complex.exp (-L (e.symm v))
    have hg : ContDiff ℝ ∞ g :=
      (f.smooth'.comp e.symm.contDiff).mul (L.contDiff.comp e.symm.contDiff).neg.cexp
    have hs : HasCompactSupport g :=
      (hf.comp_homeomorph e.symm.toHomeomorph).mul_right
        (f' := fun v => Complex.exp (-L (e.symm v)))
    have hi : HasCompactSupport (iteratedFDeriv ℝ j g) := hs.iteratedFDeriv j
    have hc : Continuous (fun v => ‖v‖^k * ‖iteratedFDeriv ℝ j g v‖) :=
      (continuous_norm.pow _).mul (hg.continuous_iteratedFDeriv (mod_cast le_top)).norm
    obtain ⟨B,hB⟩ := hi.exists_bound_of_continuousOn hc.continuousOn
    refine ⟨max B 0,fun v => ?_⟩
    change ‖v‖^k * ‖iteratedFDeriv ℝ j g v‖ ≤ _
    by_cases h : iteratedFDeriv ℝ j g v = 0
    · simp [h]
    exact (le_abs_self _).trans ((hB v (subset_closure h)).trans (le_max_left _ _))

variable [MeasurableSpace H] [BorelSpace H]

set_option maxHeartbeats 1100000 in
theorem reconstruct (hl : L ∈ interior A) (f : SchwartzMap P ℂ)
    (hf : HasCompactSupport ⇑f) :
    (translated_tests hl (waves_re e) (FourierTransform.fourierCLE ℂ (SchwartzMap _ ℂ)
      (undamp e L f hf)) volume).test = Carriers.cut A zero_lt_one f := by
  let F := undamp e L f hf
  let φ := FourierTransform.fourierCLE ℂ (SchwartzMap _ ℂ) F
  apply SchwartzMap.ext
  intro p
  have hinv : (∫ v, Complex.exp (waves e v p) • φ v) = F (e p) := by
    have ht : (FourierTransform.fourierCLE ℂ (SchwartzMap _ ℂ)).symm φ = F :=
      ContinuousLinearEquiv.symm_apply_apply _ _
    have hp := congrArg (fun g : SchwartzMap H ℂ => g (e p)) ht
    change (FourierTransform.fourierCLE ℂ (SchwartzMap _ ℂ)).symm φ (e p) = F (e p) at hp
    rw [FourierTransform.fourierCLE_symm_apply,SchwartzMap.fourierInv_coe,Real.fourierInv_eq'] at hp
    exact hp
  change (∫ v, φ v • packet A (L + waves e v) p) = cutoff A zero_lt_one p • f p
  calc
    _ = cutoff A zero_lt_one p • (Complex.exp (L p) *
          (∫ v, Complex.exp (waves e v p) • φ v)) := by
      rw [← integral_const_mul,← integral_smul]
      apply integral_congr_ae
      filter_upwards with v
      rw [packet_apply (translate_mem hl (waves_re e) v),add_apply,
        Complex.exp_add]
      simp only [Complex.real_smul,smul_eq_mul]
      ring
    _ = _ := by
      rw [hinv]
      change cutoff A zero_lt_one p • (Complex.exp (L p) *
        (f (e.symm (e p)) * Complex.exp (-L (e.symm (e p))))) = _
      rw [ContinuousLinearEquiv.symm_apply_apply,mul_left_comm,
        ← Complex.exp_add,add_neg_cancel,Complex.exp_zero,mul_one]

set_option maxHeartbeats 850000 in
include e in
theorem compact_zero (hs : OnCompact A W) (hl : L ∈ interior A)
    (hz : ∀ M : Form P, (∀ p, (M p).re = (L p).re) → W (packet A M) = 0)
    (f : SchwartzMap P ℂ) (hf : HasCompactSupport ⇑f) : W f = 0 := by
  have hcut : HasCompactSupport ⇑(Carriers.cut A zero_lt_one f) :=
    hf.smul_left (f := cutoff A zero_lt_one)
  have hdiff : HasCompactSupport (⇑f - ⇑(Carriers.cut A zero_lt_one f)) := by
    rw [sub_eq_add_neg]
    exact hf.add hcut.neg
  have he : W (f - Carriers.cut A zero_lt_one f) = 0 := by
    refine hs _ hdiff ?_
    intro p hp
    filter_upwards [near zero_lt_one f hp] with x hx
    exact sub_eq_zero.mpr hx.symm
  rw [map_sub,sub_eq_zero] at he
  rw [he,← reconstruct e hl f hf,interchange]
  have hh (v : H) : W (packet A (L + waves e v)) = 0 :=
    hz _ (fun p => by rw [add_apply,Complex.add_re,waves_re,add_zero])
  simp only [_root_.map_smul,hh,smul_zero,integral_zero]

end Coordinates

theorem slice_unique (hs : OnCompact A W) (hl : L ∈ interior A)
    (hz : ∀ M : Form P, (∀ p, (M p).re = (L p).re) → W (packet A M) = 0) :
    W = 0 := by
  let H := EuclideanSpace ℝ (Fin (Module.finrank ℝ P))
  obtain ⟨e⟩ := FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq
    (show Module.finrank ℝ P = Module.finrank ℝ H by simp [H])
  ext f
  have he (r : ℝ) : W (tail f r) = W f := by
    have hx := compact_zero e hs hl hz _ (compact f r)
    rw [map_sub,sub_eq_zero] at hx
    exact hx.symm
  have ht := (W.continuous.tendsto 0).comp (tail_small f)
  rw [map_zero] at ht
  exact tendsto_nhds_unique (show Tendsto (W ∘ tail f) atTop (𝓝 (W f)) by
    simpa only [Function.comp_def,he] using!
      (tendsto_const_nhds (x := W f) (f := (atTop : Filter ℝ)))) ht

end
end TensorWightman.Residual
end

section
namespace TensorWightman.Flux
noncomputable section
open Finset

abbrev Ix := Fin 4

variable {V : Type} [AddCommGroup V]

end
end TensorWightman.Flux
end

section
namespace TensorWightman.Polarization
noncomputable section
open Flux
abbrev Momentum := Ix → ℝ

end
end TensorWightman.Polarization
end

section
open MeasureTheory Set Filter Topology
open scoped FourierTransform RealInnerProductSpace
noncomputable section
namespace TensorWightman.QFT
section Smooth
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Compactly supported smooth functions, with the Schwartz bounds filled in. -/
def testOfCompact (f : P → ℂ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    SchwartzMap P ℂ where
  toFun := f
  smooth' := hf
  decay' k j := by
    have h : HasCompactSupport (iteratedFDeriv ℝ j f) := hc.iteratedFDeriv j
    have hcont : Continuous (fun x => ‖x‖^k * ‖iteratedFDeriv ℝ j f x‖) :=
      (continuous_norm.pow _).mul (hf.continuous_iteratedFDeriv (mod_cast le_top)).norm
    obtain ⟨B,hB⟩ := h.exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max B 0,fun x => ?_⟩
    by_cases h0 : iteratedFDeriv ℝ j f x = 0
    · simp [h0]
    exact (le_abs_self _).trans ((hB x (subset_closure h0)).trans (le_max_left _ _))

variable [FiniteDimensional ℝ P]

/-- A countable bounded approximation for the indicator of any open set.
The cutoffs make the approximants compact even for an unbounded set. -/
lemma approximate {s : Set P} (hs : IsOpen s) :
    ∃ g : ℕ → P → ℝ, (∀ n, ContDiff ℝ ∞ (g n)) ∧ (∀ n, HasCompactSupport (g n)) ∧
    (∀ n p, ‖g n p‖ ≤ 1) ∧ ∀ p, Tendsto (fun n => g n p) atTop (𝓝 (s.indicator 1 p)) := by
  obtain ⟨f,hf,hd,hr⟩ := hs.exists_contDiff_support_eq (n := ⊤)
  let c (n : ℕ) : ContDiffBump (0:P) :=
    ⟨n+1,n+2,by positivity,by linarith⟩
  let g (n : ℕ) (p : P) := c n p * (1 - (1-f p)^n)
  refine ⟨g,fun n => (c n).contDiff.mul
    (contDiff_const.sub ((contDiff_const.sub hd).pow n)),fun n =>
      (c n).hasCompactSupport.mul_right (f' := fun p => 1 - (1-f p)^n),?_,?_⟩
  · intro n p
    obtain ⟨lo,hi⟩ := hr (mem_range_self p)
    have a := sub_nonneg.mpr hi
    have b : (1 - f p)^n ≤ 1 := pow_le_one₀ a (sub_le_self _ lo)
    have d := pow_nonneg a n
    rw [Real.norm_of_nonneg (show 0 ≤ g n p from mul_nonneg (c n).nonneg (sub_nonneg.mpr b))]
    exact (mul_le_of_le_one_left (sub_nonneg.mpr b) (c n).le_one).trans (sub_le_self _ d)
  · intro p
    have he : (fun n => g n p) =ᶠ[atTop] (fun n => 1-(1-f p)^n) := by
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖p‖)] with n hn
      have hc : p ∈ Metric.closedBall 0 (c n).rIn := by
        rw [Metric.mem_closedBall,dist_zero_right]
        exact hn.trans (le_add_of_nonneg_right zero_le_one)
      simp only [g,(c n).one_of_mem_closedBall hc,one_mul]
    apply Tendsto.congr' he.symm
    by_cases hp : p ∈ s
    · rw [indicator_of_mem hp,Pi.one_apply]
      have h0 : f p ≠ 0 := by rwa [← Function.mem_support,hf]
      have hpos := lt_of_le_of_ne (hr (mem_range_self p)).1 (Ne.symm h0)
      have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr (hr (mem_range_self p)).2)
        (sub_lt_self 1 hpos)
      simpa only [sub_zero] using! (tendsto_const_nhds (x := (1:ℝ))).sub ht
    · have h0 : f p = 0 := by simpa only [← hf,Function.mem_support,not_not] using! hp
      simp [h0,hp]
variable [MeasurableSpace P] [BorelSpace P]

/-- Compact smooth tests determine a finite measure. -/
theorem measure_ext_schwartz {μ ν : Measure P} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ f : SchwartzMap P ℂ, (∫ p, f p ∂μ) = ∫ p, f p ∂ν) : μ = ν := by
  have open_eq (s : Set P) (hs : IsOpen s) : μ s = ν s := by
    obtain ⟨g,hg,hc,hb,hl⟩ := approximate hs
    have eq (n : ℕ) : (∫ p, g n p ∂μ) = ∫ p, g n p ∂ν := by
      have hd := Complex.ofRealCLM.contDiff.comp (hg n)
      have hκ : HasCompactSupport (Complex.ofReal ∘ g n) := (hc n).comp_left Complex.ofReal_zero
      have he := h (testOfCompact _ hd hκ)
      change (∫ p, (g n p : ℂ) ∂μ) = (∫ p, (g n p : ℂ) ∂ν) at he
      exact Complex.ofReal_injective ((integral_ofReal (𝕜 := ℂ) (μ := μ) (f := g n)).symm.trans
        (he.trans (integral_ofReal (𝕜 := ℂ) (μ := ν) (f := g n))))
    have ht (ρ : Measure P) [IsFiniteMeasure ρ] :
        Tendsto (fun n => ∫ p, g n p ∂ρ) atTop (𝓝 (ρ s).toReal) := by
      rw [← Measure.real,← integral_indicator_one hs.measurableSet]
      exact tendsto_integral_of_dominated_convergence (fun _ => 1)
        (fun n => (hg n).continuous.aestronglyMeasurable) (integrable_const _)
        (fun n => ae_of_all _ (hb n)) (ae_of_all _ hl)
    simpa only [ENNReal.ofReal_toReal (measure_ne_top _ _)] using!
      congrArg ENNReal.ofReal (tendsto_nhds_unique ((ht μ).congr (fun n => eq n)) (ht ν))
  apply Measure.ext
  intro s _
  rw [s.measure_eq_iInf_isOpen μ,s.measure_eq_iInf_isOpen ν]
  exact iInf_congr fun U => iInf_congr fun _ => iInf_congr fun hU => open_eq U hU

end Smooth

section Fourier
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]

/-- Positive sign for the inverse Fourier kernel. -/
def mode (v p : H) : ℂ := Complex.exp ((↑(2 * Real.pi * ⟪v,p⟫) : ℂ) * Complex.I)

lemma expansion (μ : Measure H) [IsFiniteMeasure μ] (f : SchwartzMap H ℂ) :
    (∫ p, f p ∂μ) =
      ∫ v, (∫ p, mode v p ∂μ) * (FourierTransform.fourierCLE ℂ (SchwartzMap _ ℂ) f) v := by
  let φ := FourierTransform.fourierCLE ℂ (SchwartzMap _ ℂ) f
  have inv (p : H) : f p = ∫ v, mode v p * φ v := by
    have he : (FourierTransform.fourierCLE ℂ (SchwartzMap _ ℂ)).symm φ = f :=
      ContinuousLinearEquiv.symm_apply_apply _ _
    have h := congrArg (fun F : SchwartzMap H ℂ => F p) he
    change (FourierTransform.fourierCLE ℂ (SchwartzMap _ ℂ)).symm φ p = f p at h
    rw [FourierTransform.fourierCLE_symm_apply,SchwartzMap.fourierInv_coe,Real.fourierInv_eq'] at h
    exact h.symm
  have hi : Integrable (Function.uncurry fun p v => mode v p * φ v) (μ.prod volume) := by
    apply ((integrable_const (μ := μ) (1:ℝ)).mul_prod (φ.integrable (μ := volume)).norm).mono'
    · have hc : Continuous (fun u : H × H => mode u.2 u.1 * φ u.2) := by
        unfold mode
        exact Continuous.mul (Continuous.cexp (Continuous.mul
          (Complex.continuous_ofReal.comp (continuous_const.mul
            (continuous_snd.inner continuous_fst))) continuous_const))
          (φ.continuous.comp continuous_snd)
      exact hc.aestronglyMeasurable
    · filter_upwards with u
      change ‖mode u.2 u.1 * φ u.2‖ ≤ 1 * ‖φ u.2‖
      rw [norm_mul,mode,Complex.norm_exp_ofReal_mul_I]
  calc
    _ = ∫ p, ∫ v, mode v p * φ v ∂volume ∂μ := integral_congr_ae (ae_of_all _ inv)
    _ = ∫ v, ∫ p, mode v p * φ v ∂μ := integral_integral_swap hi
    _ = _ := by simp only [integral_mul_const,φ]

theorem measure_ext_fourier {μ ν : Measure H} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ v, (∫ p, mode v p ∂μ) = ∫ p, mode v p ∂ν) : μ = ν := by
  apply measure_ext_schwartz
  intro f
  rw [expansion μ f, expansion ν f]
  simp only [h]

end Fourier
open Profile

/-- The metric is (+---). Spatial components of p here are contravariant. -/
def mink (q p : Four) : ℝ := q.1 * p.1 - Pairing.dot q.2 p.2
def character (q p : Four) := Complex.exp (↑(mink q p) * Complex.I)
def coeff (μ : Measure Four) (q : Four) : ℂ := ∫ p, character q p ∂μ

lemma continuous_character (q : Four) : Continuous (character q) := by
  unfold character mink Pairing.dot
  fun_prop

abbrev H4 := EuclideanSpace ℝ (Fin 4)
def coords : Four ≃L[ℝ] H4 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => WithLp.toLp 2 ![p.1,p.2.1,p.2.2.1,p.2.2.2]
      invFun := fun v => (v 0,v 1,v 2,v 3)
      left_inv := fun _ => rfl
      right_inv := by intro v; ext i; fin_cases i <;> rfl
      map_add' := by intro x y; ext i; fin_cases i <;> rfl
      map_smul' := by intro r x; ext i; fin_cases i <;> rfl }

def dual (v : H4) : Four := (2 * Real.pi) • (v 0,-v 1,-v 2,-v 3)

lemma phase (v : H4) (p : Four) : mode v (coords p) = character (dual v) p := by
  unfold mode character
  have he : (2 * Real.pi) * ⟪v, coords p⟫ = mink (dual v) p := by
    change (2 * Real.pi) * ⟪v, (WithLp.toLp 2 ![p.1,p.2.1,p.2.2.1,p.2.2.2] : H4)⟫ = _
    simp [PiLp.inner_apply, Fin.sum_univ_succ, mink, Pairing.dot, dual]
    ring!
  rw [he]

lemma coeff_mode (μ : Measure Four) (v : H4) :
    (∫ p, mode v p ∂μ.map coords) = coeff μ (dual v) := by
  have hc : Continuous (mode v) := Continuous.cexp (Continuous.mul
    (Complex.continuous_ofReal.comp (continuous_const.mul
      (continuous_const.inner continuous_id))) continuous_const)
  rw [integral_map coords.continuous.measurable.aemeasurable hc.aestronglyMeasurable]
  simp only [phase,coeff]

/-- Fourier uniqueness with time-first physical momenta and positive phases. -/
theorem coeff_ext {μ ν : Measure Four} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ q, coeff μ q = coeff ν q) : μ = ν := by
  have e : μ.map coords = ν.map coords := measure_ext_fourier fun v => by
    rw [coeff_mode,coeff_mode,h]
  have t := congrArg (Measure.map (coords.symm : H4 → Four)) e
  rw [Measure.map_map coords.symm.continuous.measurable coords.continuous.measurable,
      Measure.map_map coords.symm.continuous.measurable coords.continuous.measurable] at t
  have hid : (coords.symm : H4 → Four) ∘ (coords : Four → H4) = id :=
    funext (fun p => coords.symm_apply_apply p)
  rwa [hid,Measure.map_id,Measure.map_id] at t

end TensorWightman.QFT
end
end

section
open Set Filter Topology
open scoped RealInnerProductSpace
noncomputable section
namespace TensorWightman.QFT
open Profile Pairing

def γ (b : Space3) : ℝ := Real.sqrt (1 + dot b b)
def boost (b : Space3) (p : Four) : Four :=
  (γ b * p.1 - dot b p.2, p.2 + (dot b p.2 / (1 + γ b) - p.1) • b)

lemma dot_swap (u v : Space3) : dot u v = dot v u := by unfold dot; ring
lemma dot_scal (b v : Space3) (r : ℝ) : dot (r • b) v = r * dot b v := by
  simp [dot]; ring
lemma dot_add' (u v w : Space3) : dot u (v+w) = dot u v + dot u w := by
  simp [dot]; ring
lemma dot_scale' (b v : Space3) (r : ℝ) : dot v (r • b) = r * dot v b := by
  simp [dot]; ring
lemma dot_neg' (b v : Space3) : dot (-b) v = -dot b v := by simp [dot]; ring
lemma dot_neg'' (b v : Space3) : dot b (-v) = -dot b v := by simp [dot]; ring
lemma γ_neg (b : Space3) : γ (-b) = γ b := by simp [γ, dot_neg', dot_neg'']
lemma γ_pos (b : Space3) : 0 < γ b :=
  Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg zero_lt_one (Spectrum.sq_nonneg b))
lemma γ_sq (b : Space3) : γ b ^ 2 = 1 + dot b b :=
  Real.sq_sqrt (add_nonneg zero_le_one (Spectrum.sq_nonneg b))
lemma γ_den (b : Space3) : 0 < 1 + γ b := add_pos zero_lt_one (γ_pos _)

lemma dual_boost (q : Four) (b : Space3) (p : Four) : mink q (boost b p) = mink (boost (-b) q) p := by
  simp only [mink,boost,γ_neg,dot_neg',dot_add',dot_scale',dot_swap q.2 b]
  rw [dot_swap (q.2 + _) p.2, dot_add', dot_scale',dot_neg'', dot_swap p.2 b,dot_swap p.2 q.2]
  ring

lemma inverse (b : Space3) (p : Four) : boost (-b) (boost b p) = p := by
  have e := γ_sq b
  have h := (γ_den b).ne'
  let d := dot b p.2 / (1 + γ b) - p.1
  have hd : (1 + γ b)*d = dot b p.2 - (1 + γ b)*p.1 := by
    dsimp only [d]
    rw [mul_sub,mul_div_cancel₀ _ h]
  have ht : (boost b p).1 = -p.1 - (1+γ b)*d := by
    simp only [boost,hd]; ring
  have hx : (boost b p).2 = p.2 + d • b := rfl
  have he : dot (-b) (boost b p).2 = (1+γ b) * (d + (boost b p).1) := by
    rw [hx,dot_neg',dot_add',dot_scale',ht]
    linear_combination d * e + hd
  have hd' : dot (-b) (boost b p).2 / (1+γ b) - (boost b p).1 = d := by
    rw [he,mul_div_cancel_left₀ _ h,add_sub_cancel_right]
  change (γ (-b) * (boost b p).1 - dot (-b) (boost b p).2,
    (boost b p).2 + (dot (-b) (boost b p).2 / (1 + γ (-b)) - (boost b p).1) • (-b)) = p
  rw [γ_neg,hd',he,ht,hx,smul_neg,add_neg_cancel_right]
  exact Prod.ext (by dsimp; ring) rfl
lemma boost_zero (b : Space3) : boost b 0 = 0 := by
  simp [boost,dot]
lemma zero_boost (p : Four) : boost 0 p = p := by
  simp [boost,γ,dot]
lemma zero_iff (b : Space3) (p : Four) : boost b p = 0 ↔ p = 0 :=
  ⟨fun h => by rw [← inverse b p,h,boost_zero],fun h => by rw [h,boost_zero]⟩

lemma isometry (b : Space3) (q p : Four) :
    mink (boost b q) (boost b p) = mink q p := by rw [dual_boost,inverse]

def B (b : Space3) : Four →L[ℝ] Four :=
  LinearMap.toContinuousLinearMap {
    toFun := boost b
    map_add' := by
      intro p q
      simp only [boost,Prod.fst_add,Prod.snd_add,dot_add',Prod.mk_add_mk]
      apply Prod.ext
      · dsimp; ring
      · change _ + _ • b = _ + _ • b + (_ + _ • b)
        rw [add_div,add_sub_add_comm,add_smul]
        abel
    map_smul' := by
      intro r p
      simp only [boost, RingHom.id_apply, Prod.smul_fst, Prod.smul_snd,dot_scale']
      apply Prod.ext
      · simp; ring
      · change r • p.2 + (r * dot b p.2 / (1 + γ b) - r*p.1) • b =
          r • (p.2 + (dot b p.2 / (1 + γ b) - p.1) • b)
        rw [smul_add, smul_smul,mul_sub,mul_div_assoc] }

lemma B_apply (b : Space3) (p : Four) : B b p = boost b p := rfl

lemma param_cont : Continuous B := by
  rw [continuous_clm_apply]
  intro p
  simp only [B_apply, boost]
  have hg : Continuous γ := by unfold γ dot; fun_prop
  have hd : Continuous (fun b => dot b p.2) := by unfold dot; fun_prop
  have hc : Continuous (fun b => dot b p.2 / (1+γ b)) :=
    hd.div (continuous_const.add hg) (fun b => (γ_den b).ne')
  exact (hg.mul continuous_const |>.sub hd).prodMk
    (continuous_const.add ((hc.sub continuous_const).smul continuous_id))

lemma det_inverse (b : Space3) : (B (-b)).det * (B b).det = 1 := by
  change LinearMap.det (B (-b)).toLinearMap * LinearMap.det (B b).toLinearMap = 1
  rw [← LinearMap.det_comp]
  have e : (B (-b)).toLinearMap.comp (B b).toLinearMap = LinearMap.id :=
    LinearMap.ext (inverse b)
  rw [e,LinearMap.det_id]

lemma det_symm (b : Space3) : (B (-b)).det = (B b).det := by
  let T : Four →ₗ[ℝ] Four :=
    { toFun := fun p => (-p.1,p.2)
      map_add' := by intro p q; simp [add_comm]
      map_smul' := by intro r p; simp }
  have he : (B (-b)).toLinearMap = T.comp ((B b).toLinearMap.comp T) := by
    apply LinearMap.ext
    intro p
    change boost (-b) p = (-(boost b (-p.1,p.2)).1,(boost b (-p.1,p.2)).2)
    simp only [boost,γ_neg,dot_neg',smul_neg,← neg_smul]
    congr 1
    · ring
    · congr 2; ring
  have ht : T.comp T = LinearMap.id := by
    apply LinearMap.ext
    intro p
    change (- - p.1,p.2) = p
    simp
  have hs := congrArg LinearMap.det ht
  rw [LinearMap.det_comp,LinearMap.det_id] at hs
  simp only [ContinuousLinearMap.det,he,LinearMap.det_comp]
  rw [mul_left_comm,hs,mul_one]

/-- Orientation is proved by deforming the boost to the identity. -/
theorem det_boost (b : Space3) : (B b).det = 1 := by
  have hs (a : Space3) : (B a).det * (B a).det = 1 := by
    simpa only [det_symm] using! det_inverse a
  have hn : 0 < (B b).det := by
    by_contra! hn
    have hi : (B 0).det = 1 := by
      have he : (B 0).toLinearMap = LinearMap.id := LinearMap.ext zero_boost
      rw [ContinuousLinearMap.det,he,LinearMap.det_id]
    have hc : Continuous (fun a => (B a).det) :=
      ContinuousLinearMap.continuous_det.comp param_cont
    obtain ⟨a,_,ha⟩ := isPreconnected_univ.intermediate_value (mem_univ b)
      (mem_univ 0) hc.continuousOn (show 0 ∈ Icc ((B b).det) ((B 0).det) from
        ⟨hn,hi ▸ zero_le_one⟩)
    have h := hs a
    simp only [ha,zero_mul,zero_ne_one] at h
  nlinarith [hs b]
def future (p : Four) : Prop := 0 ≤ p.1 ∧ 0 ≤ mink p p

lemma cone_tip {p : Four} (hs : 0 ≤ mink p p) (hp : p.1 = 0) : p = 0 := by
  rw [mink,hp,zero_mul,zero_sub,neg_nonneg,dot] at hs
  refine Prod.ext hp (Prod.ext ?_ (Prod.ext ?_ ?_))
  all_goals
    apply sq_eq_zero_iff.mp
    nlinarith [sq_nonneg p.2.1, sq_nonneg p.2.2.1,sq_nonneg p.2.2.2]

lemma preserves_future (b : Space3) {p : Four} (hp : future p) : future (boost b p) := by
  have h (a) : 0 ≤ mink (boost a p) (boost a p) := (isometry a p p).symm ▸ hp.2
  refine ⟨?_,h b⟩
  by_contra! hn
  have hc : Continuous (fun a => (boost a p).1) :=
    ((continuous_clm_apply.mp param_cont) p).fst
  obtain ⟨a,_,ha⟩ := isPreconnected_univ.intermediate_value (mem_univ b)
    (mem_univ 0) hc.continuousOn (show 0 ∈ Icc ((boost b p).1) ((boost 0 p).1) from
      ⟨hn.le,by rw [zero_boost]; exact hp.1⟩)
  have hz := (zero_iff a p).mp (cone_tip (h a) ha)
  simp [hz,boost_zero] at hn

lemma boost_future_iff (b : Space3) (p : Four) : future (boost b p) ↔ future p :=
  ⟨fun hp => by simpa only [inverse] using! preserves_future (-b) hp,preserves_future b⟩

/-- Coordinates for the proper orthochronous Lorentz group. Only its
action and ordinary composition will be needed in the representation. -/
structure Lorentz where
  toCLM : Four →L[ℝ] Four
  invCLM : Four →L[ℝ] Four
  left : Function.LeftInverse invCLM toCLM
  right : Function.RightInverse invCLM toCLM
  det : toCLM.det = 1
  metric : ∀ q p, mink (toCLM q) (toCLM p) = mink q p
  cone : ∀ p, future (toCLM p) ↔ future p

def frame (b : Space3) : Lorentz where
  toCLM := B b
  invCLM := B (-b)
  left := inverse b
  right := by intro p; simpa only [neg_neg] using! inverse (-b) p
  det := det_boost b
  metric := isometry b
  cone := boost_future_iff b

end TensorWightman.QFT
end
end

section
open MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section
namespace TensorWightman.QFT
open Profile

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The fragment of a Poincaré action used here. Coordinate faithfulness
and the availability of the Lorentz frames follow from a parametrization
by (proper orthochronous transformation, translation). -/
structure Action (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  G : Type
  [mul : Mul G]
  linear : G → Lorentz
  shift : G → Four
  full : ∀ L : Lorentz, ∃ g, (linear g).toCLM = L.toCLM
  faithful : ∀ g h, (linear g).toCLM = (linear h).toCLM → shift g = shift h → g = h
  trans : Four → G
  lin_trans : ∀ x, (linear (trans x)).toCLM = ContinuousLinearMap.id ℝ _
  shift_trans : ∀ x, shift (trans x) = x
  lin_prod : ∀ g h, (linear (g*h)).toCLM = (linear g).toCLM.comp (linear h).toCLM
  shift_prod : ∀ g h, shift (g*h) = (linear g).toCLM (shift h) + shift g
  U : G → E →L[ℂ] E
  unitary : ∀ g u, ‖U g u‖ = ‖u‖
  product : ∀ g h, U (g*h) = (U g).comp (U h)

attribute [instance] Action.mul

namespace Action
variable (A : Action E)

/-- Unitarity is supplied just as a norm identity. -/
def iso (g : A.G) : E →ₗᵢ[ℂ] E :=
  ⟨(A.U g).toLinearMap,A.unitary g⟩
lemma inner (g : A.G) (u v : E) : ⟪A.U g u,A.U g v⟫_ℂ = ⟪u,v⟫_ℂ :=
  (A.iso g).inner_map_map _ _

def T (q : Four) := A.U (A.trans q)

lemma at_zero (v : E) : A.T 0 v = v := by
  have h : A.trans 0 * A.trans 0 = A.trans 0 := by
    apply A.faithful
    · rw [A.lin_prod,A.lin_trans]
      rfl
    · rw [A.shift_prod,A.shift_trans,A.lin_trans]
      simp
  have hc := congrArg (fun g => A.U g v) h
  rw [A.product] at hc
  exact (A.iso _).injective hc

lemma pureExists (b : Space3) : ∃ g : A.G, (A.linear g).toCLM = B b ∧ A.shift g = 0 := by
  obtain ⟨g,hg⟩ := A.full (frame b)
  refine ⟨A.trans (-A.shift g) * g,?_,?_⟩
  · rw [A.lin_prod,A.lin_trans,hg]
    rfl
  · rw [A.shift_prod,A.shift_trans,A.lin_trans]
    simp

def pureBoost (b : Space3) : A.G := (A.pureExists b).choose

lemma linear_boost (b : Space3) : (A.linear (A.pureBoost b)).toCLM = B b :=
  (A.pureExists b).choose_spec.1
lemma shift_boost (b : Space3) : A.shift (A.pureBoost b) = 0 :=
  (A.pureExists b).choose_spec.2

/-- The scalar Fourier identity in W0, in momentum coordinates dual to
our convention for translations. -/
def Represents (μ : E → Measure Four) : Prop :=
  ∀ u q, coeff (μ u) q = ⟪u,A.T q u⟫_ℂ

end Action
/-- Joint energy-momentum projections and their scalar laws, as in the
operator formulation of W0. No transformation rule is included. -/
structure PVM (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] where
  P : Set Four → E →L[ℂ] E
  empty : P ∅ = 0
  univ : P Set.univ = ContinuousLinearMap.id ℂ E
  inter : ∀ S T, MeasurableSet S → MeasurableSet T → (P S).comp (P T) = P (S ∩ T)
  adjoint : ∀ S, MeasurableSet S → ContinuousLinearMap.adjoint (P S) = P S
  additive : ∀ R : ℕ → Set Four, (∀ i, MeasurableSet (R i)) →
    Pairwise (fun i j => Disjoint (R i) (R j)) → ∀ u, HasSum (fun i => P (R i) u) (P (⋃ i, R i) u)
  μ : E → Measure Four
  finite : ∀ u, IsFiniteMeasure (μ u)
  diag : ∀ S, MeasurableSet S → ∀ u, ((μ u S).toReal : ℂ) = ⟪u,P S u⟫_ℂ

attribute [instance] PVM.finite
variable [CompleteSpace E]

end TensorWightman.QFT
end
end
