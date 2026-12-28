module

public import TensorWightman.Fourier
public import TensorWightman.Carriers

@[expose] public section

open scoped ContDiff

/-!
# Pointwise tests on sets with dense interior

If a smooth test vanishes on a set contained in the closure of its
interior, every derivative vanishes there as well. A shrinking
neighbourhood cutoff now costs arbitrarily little in each Schwartz
seminorm. Thus pointwise vanishing suffices for a distribution carried
by this set. This applies to the product of forward cones and to the
non-spacelike locus of an adjacent pair. It would fail for a
hyperplane, where normal derivatives of a delta distribution matter.
-/

noncomputable section
open MeasureTheory Function Set Metric Filter Topology

namespace TensorWightman.Carriers
open Residual

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {A : Set P} {f : SchwartzMap P ℂ}

def FlatOn (A : Set P) (f : SchwartzMap P ℂ) : Prop :=
  ∀ i : ℕ, ∀ a ∈ A, iteratedFDeriv ℝ i f a = 0

lemma flat_of_zero (ha : A ⊆ closure (interior A)) (hz : ∀ x ∈ A, f x = 0) : FlatOn A f := by
  intro i x hx
  have h : EqOn (iteratedFDeriv ℝ i f) (fun _ => 0) (interior A) := by
    intro y hy
    by_contra hn
    have he : ⇑f =ᶠ[𝓝 y] (fun _ => 0) := by
      filter_upwards [mem_interior_iff_mem_nhds.mp hy] with z hz'
      exact hz _ hz'
    exact (notMem_tsupport_iff_eventuallyEq.mpr he) (support_iteratedFDeriv_subset i hn)
  exact h.closure (f.smooth'.continuous_iteratedFDeriv (mod_cast le_top)) continuous_const (ha hx)

lemma FlatOn.bound_jet (h : FlatOn A f) {a : P} (ha : a ∈ A) {δ : ℝ} (hδ : 0 ≤ δ)
    (N l i : ℕ) (hi : i + l ≤ N) (x : P) (hx : dist x a ≤ δ) :
    ‖iteratedFDeriv ℝ i f x‖ ≤ bound f 0 N * δ ^ l := by
  induction l generalizing i x with
  | zero =>
    simpa only [pow_zero,one_mul,mul_one] using! bounded f 0 N i (by omega) x
  | succ l ih =>
    have he : ∀ y ∈ closedBall a δ,
        ‖fderiv ℝ (iteratedFDeriv ℝ i f) y‖ ≤ bound f 0 N * δ ^ l := by
      intro y hy
      rw [norm_fderiv_iteratedFDeriv]
      exact ih (i+1) (by omega) y hy
    have hb := (convex_closedBall a δ).norm_image_sub_le_of_norm_fderiv_le
      (fun y _ => f.smooth'.differentiable_iteratedFDeriv (m := i) (mod_cast ENat.natCast_lt_top i) y) he
      (x := a) (y := x) (mem_closedBall_self hδ) (mem_closedBall.mpr hx)
    change ‖iteratedFDeriv ℝ i f x - iteratedFDeriv ℝ i f a‖ ≤ _ at hb
    rw [h i a ha,sub_zero] at hb
    rw [pow_succ,← mul_assoc]
    exact hb.trans (mul_le_mul_of_nonneg_left (by rwa [dist_eq_norm] at hx)
      (mul_nonneg (bound_nonneg _ _ _) (pow_nonneg hδ _)))

variable [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]

def dilate (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] (r : ℝ) : P →L[ℝ] P :=
  r • ContinuousLinearMap.id ℝ P

def maskNear (A : Set P) (r : ℝ) : P → ℝ :=
  cutoff (dilate P r '' A) zero_lt_one ∘ dilate P r

lemma mask_smooth (A : Set P) (r : ℝ) : ContDiff ℝ ∞ (maskNear A r) :=
  (cutoff_smooth _ _).comp (dilate P r).contDiff

lemma mask_one (r : ℝ) {x : P} (hx : x ∈ A) :
    maskNear A r =ᶠ[𝓝 x] (fun _ => 1) := by
  have he : dilate P r x ∈ thickening ((1:ℝ)/8) (dilate P r '' A) :=
    mem_thickening_iff.mpr ⟨_,mem_image_of_mem _ hx,by rw [dist_self]; positivity⟩
  filter_upwards [((dilate P r).continuous.tendsto x).eventually
    (isOpen_thickening.mem_nhds he)] with y hy
  exact cutoff_one zero_lt_one hy

lemma mask_jet (i : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (A : Set P) (r : ℝ), 0 ≤ r → ∀ x : P,
      ‖iteratedFDeriv ℝ i (maskNear A r) x‖ ≤ B * r ^ i := by
  obtain ⟨B,hB⟩ := cutoff_bounds P zero_lt_one i
  have h0 : 0 ≤ B := (norm_nonneg _).trans (hB ∅ 0)
  refine ⟨B,h0,fun A r hr x => ?_⟩
  have hh : ‖dilate P r‖ ≤ r :=
    ContinuousLinearMap.opNorm_le_bound _ hr fun y => by
      change ‖r • y‖ ≤ _
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hr]
  rw [maskNear,(dilate P r).iteratedFDeriv_comp_right (cutoff_smooth _ _) x (mod_cast le_top)]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact mul_le_mul (hB _ _) (pow_le_pow_left₀ (norm_nonneg _) hh _) (by positivity) h0

lemma mask_close {r : ℝ} (hr : 0 < r) {x : P} (hx : x ∈ tsupport (maskNear A r)) :
    ∃ a ∈ A, dist x a ≤ r⁻¹ := by
  have hm : dilate P r x ∈ tsupport (cutoff (dilate P r '' A) zero_lt_one) := by
    by_contra hn
    apply absurd hx
    apply notMem_tsupport_iff_eventuallyEq.mpr
    have he := (notMem_tsupport_iff_eventuallyEq.mp hn).comp_tendsto
        ((dilate P r).continuous.tendsto x)
    exact he
  obtain ⟨_,⟨a,ha,rfl⟩,hd⟩ := mem_thickening_iff.mp (cutoff_support _ zero_lt_one hm)
  refine ⟨a,ha,?_⟩
  rw [dist_eq_norm,← map_sub] at hd
  change ‖r • (x - a)‖ < (1:ℝ)/2 at hd
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr] at hd
  rw [dist_eq_norm,← one_div,le_div_iff₀ hr,mul_comm]
  linarith

def nearTest (A : Set P) (hf : HasCompactSupport ⇑f) (r : ℝ) : SchwartzMap P ℂ :=
  QFT.testOfCompact (fun x => maskNear A r x • f x)
    ((mask_smooth A r).smul f.smooth') (hf.smul_left (f := maskNear A r))

lemma nearTest_germ (hf : HasCompactSupport ⇑f) (r : ℝ) {x : P} (hx : x ∈ A) :
    ⇑(nearTest A hf r) =ᶠ[𝓝 x] ⇑f := by
  filter_upwards [mask_one r hx] with y hy
  change maskNear A r y • f y = f y
  rw [hy,one_smul]

private lemma cancel_powers (i : ℕ) {r : ℝ} (hr : 0 < r) (a b c : ℝ) :
    a * (b * r^i) * (c * (r⁻¹)^(i+1)) = a * b * c / r := by
  rw [inv_pow,pow_succ]
  field_simp

lemma FlatOn.decay_jet (h : FlatOn A f) (hf : HasCompactSupport ⇑f) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → ∀ x : P,
      ‖iteratedFDeriv ℝ j (nearTest A hf r) x‖ ≤ C / r := by
  choose B hB hcut using mask_jet (P := P)
  let c := bound f 0 (j+1)
  have hc : 0 ≤ c := bound_nonneg _ _ _
  let C := ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) * B i * c
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (by positivity) (hB i)) hc
  refine ⟨C,hC,fun r hr x => ?_⟩
  by_cases hm : x ∈ tsupport (maskNear A r)
  · obtain ⟨a,ha,hx⟩ := mask_close hr hm
    apply (norm_iteratedFDeriv_smul_le (mask_smooth A r) f.smooth' x (n := j) (mod_cast le_top)).trans
    dsimp only [C]
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro i hi
    have hij := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hg := h.bound_jet ha (inv_nonneg.mpr hr.le) (j+1) (i+1) (j-i) (by omega) x hx
    rw [← cancel_powers i hr]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hcut i A r hr.le x) (by positivity))
      hg (norm_nonneg _) (mul_nonneg (by positivity) (mul_nonneg (hB i) (by positivity)))
  have he : iteratedFDeriv ℝ j (nearTest A hf r) x = 0 := by
    by_contra hn
    apply (notMem_tsupport_iff_eventuallyEq.mpr
      (show ⇑(nearTest A hf r) =ᶠ[𝓝 x] (fun _ => 0) from ?_))
      (support_iteratedFDeriv_subset j hn)
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hm] with y hy
    change maskNear A r y • f y = 0
    change maskNear A r y = 0 at hy
    rw [hy,zero_smul]
  rw [he,norm_zero]
  exact div_nonneg hC hr.le

lemma FlatOn.near_small (h : FlatOn A f) (hf : HasCompactSupport ⇑f) :
    Tendsto (nearTest A hf) atTop (𝓝 0) := by
  apply ((schwartz_withSeminorms ℂ P ℂ).tendsto_nhds _ _).mpr
  rintro ⟨k,j⟩ ε hε
  obtain ⟨C,hC,hj⟩ := h.decay_jet hf j
  obtain ⟨D,hD⟩ := (show IsCompact (tsupport ⇑f) from hf).exists_bound_of_continuousOn
    (continuous_id.continuousOn)
  let M := max 0 D ^ k
  have hM : 0 ≤ M := pow_nonneg (le_max_left _ _) _
  have ht : Tendsto (fun r : ℝ => M * (C / r)) atTop (𝓝 0) := by
    simpa only [mul_zero] using!
      (tendsto_const_nhds (x := M)).mul ((tendsto_const_nhds (x := C) (f := atTop)).div_atTop
        (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop))
  filter_upwards [eventually_gt_atTop (0:ℝ),ht.eventually (gt_mem_nhds hε)] with r hr he
  rw [sub_zero]
  apply lt_of_le_of_lt _ he
  apply SchwartzMap.seminorm_le_bound ℂ _ _ _ (mul_nonneg hM (div_nonneg hC hr.le))
  intro x
  by_cases hx : x ∈ tsupport ⇑f
  · exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ((hD x hx).trans (le_max_right _ _)) _)
      (hj r hr x) (by positivity) hM
  have hz : iteratedFDeriv ℝ j (nearTest A hf r) x = 0 := by
    by_contra hn
    apply (notMem_tsupport_iff_eventuallyEq.mpr
      (show ⇑(nearTest A hf r) =ᶠ[𝓝 x] (fun _ => 0) from ?_))
      (support_iteratedFDeriv_subset j hn)
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    change maskNear A r y • f y = 0
    change f y = 0 at hy
    rw [hy,smul_zero]
  change ‖x‖ ^ k * ‖iteratedFDeriv ℝ j (nearTest A hf r) x‖ ≤ _
  rw [hz,norm_zero,mul_zero]
  exact mul_nonneg hM (div_nonneg hC hr.le)

variable {W : SchwartzMap P ℂ →L[ℂ] ℂ}

theorem OnCompact.flat (hw : OnCompact A W) (hf : HasCompactSupport ⇑f) (h : FlatOn A f) :
    W f = 0 := by
  have he (r : ℝ) : W (nearTest A hf r) = W f := by
    rw [← sub_eq_zero,← map_sub]
    apply hw
    · rw [sub_eq_add_neg]
      exact (hf.smul_left (f := maskNear A r)).add hf.neg
    intro x hx
    filter_upwards [nearTest_germ hf r hx] with y hy
    exact sub_eq_zero.mpr hy
  have ht := (W.continuous.tendsto 0).comp (h.near_small hf)
  rw [map_zero] at ht
  exact tendsto_nhds_unique (show Tendsto (W ∘ nearTest A hf) atTop (𝓝 (W f)) by
    simpa only [Function.comp_def,he] using!
      (tendsto_const_nhds (x := W f) (f := (atTop : Filter ℝ)))) ht

theorem OnCompact.pointwise (hw : OnCompact A W) (ha : A ⊆ closure (interior A))
    (hz : ∀ x ∈ A, f x = 0) : W f = 0 := by
  have he (r : ℝ) : W (tail f r) = W f := by
    symm
    rw [← sub_eq_zero,← map_sub]
    apply hw.flat (compact f r)
    apply flat_of_zero ha
    intro x hx
    change f x - cutoff {x : P | r ≤ ‖x‖} zero_lt_one x • f x = 0
    rw [hz x hx,smul_zero,sub_zero]
  have ht := (W.continuous.tendsto 0).comp (tail_small f)
  rw [map_zero] at ht
  exact tendsto_nhds_unique (show Tendsto (W ∘ tail f) atTop (𝓝 (W f)) by
    simpa only [Function.comp_def,he] using!
      (tendsto_const_nhds (x := W f) (f := (atTop : Filter ℝ)))) ht

theorem onCompact_iff_pointwise (ha : A ⊆ closure (interior A)) :
    OnCompact A W ↔ ∀ f, (∀ x ∈ A, f x = 0) → W f = 0 :=
  ⟨fun hw _ hz => hw.pointwise ha hz,fun hw f _ hz => hw f fun x hx => (hz x hx).eq_of_nhds⟩

end TensorWightman.Carriers
