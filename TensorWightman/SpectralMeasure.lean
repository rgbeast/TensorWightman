module

public import TensorWightman.Bochner
public import Mathlib.Analysis.InnerProductSpace.Completion

@[expose] public section

/-- Induction for assertions about a vector independent of its span membership proof. -/
theorem TensorWightman.span_induction {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {s : Set M} {x : M} {p : M → Prop} (hx : x ∈ Submodule.span R s)
    (mem : ∀ y ∈ s, p y) (zero : p 0)
    (add : ∀ u v, p u → p v → p (u + v)) (smul : ∀ (c : R) v, p v → p (c • v)) : p x :=
  Submodule.span_induction (p := fun y _ => p y) mem zero
    (fun u v _ _ => add u v) (fun c v _ => smul c v) hx

/-! Joint spectral projections and the positive kernel completion. -/
section
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Last
open Profile
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : Motion E} {μ ν : Measure H4} {u v : E} {S T : Set H4}

namespace Law
variable [IsFiniteMeasure μ] (h : Law M u μ)

theorem cut_sum (R : ℕ → Set H4) (hr : ∀ i, MeasurableSet (R i))
    (hd : Pairwise (fun i j => Disjoint (R i) (R j))) :
    HasSum (fun i => h.cut (hr i)) (h.cut (MeasurableSet.iUnion hr)) := by
  let A := ⋃ i, R i
  let B (t : Finset ℕ) := ⋃ i ∈ t, R i
  have hA : MeasurableSet A := MeasurableSet.iUnion hr
  have hB (t : Finset ℕ) : MeasurableSet (B t) :=
    t.measurableSet_biUnion (fun i _ => hr i)
  have hp (t : Finset ℕ) : A ∩ B t = B t :=
    inter_eq_self_of_subset_right (iUnion₂_subset fun i _ => subset_iUnion R i)
  have hs {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      {f : H4 → X} (hf : Integrable f μ) (t : Finset ℕ) :
      (∫ p in A, f p ∂μ) - ∑ i ∈ t, ∫ p in R i, f p ∂μ = ∫ p in A \ B t, f p ∂μ := by
    have he := integral_inter_add_sdiff (hB t) (hf.integrableOn (s := A))
    rw [hp,show B t = ⋃ i ∈ t, R i from rfl,
      integral_biUnion_finset t (fun i _ => hr i) (fun _ _ _ _ hn => hd hn)
        (fun _ _ => hf.integrableOn)] at he
    exact sub_eq_iff_eq_add'.mpr he.symm
  have hv (t : Finset ℕ) :
      h.cut hA - ∑ i ∈ t, h.cut (hr i) = h.cut (hA.diff (hB t)) := by
    apply ext_inner_right ℂ
    intro v
    rw [inner_sub_left,sum_inner]
    simp_rw [h.cross_set]
    exact hs (h.cross_int v) t
  have h₁ : Integrable (fun _ => (1:ℝ)) μ := integrable_const _
  have ht := hasSum_integral_iUnion hr hd h₁.integrableOn
  have hw := ((tendsto_const_nhds (x := ∫ _p in A, (1:ℝ) ∂μ)).sub ht).sqrt
  change Tendsto _ _ (𝓝 (Real.sqrt ((∫ _p in A, (1:ℝ) ∂μ) - ∫ _p in A, (1:ℝ) ∂μ))) at hw
  rw [sub_self,Real.sqrt_zero] at hw
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply hw.congr'
  filter_upwards with t
  change Real.sqrt ((∫ _p in A, (1:ℝ) ∂μ) - ∑ i ∈ t, ∫ _p in R i, (1:ℝ) ∂μ) =
    ‖(∑ i ∈ t, h.cut (hr i)) - h.cut hA‖
  rw [hs h₁ t,norm_sub_rev,hv,setIntegral_const,Measure.real,smul_eq_mul,mul_one,← h.cut_norm (hA.diff (hB t)),
    Real.sqrt_sq (norm_nonneg _)]

end Law

end TensorWightman.QFT.Last
end
end

section
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Last
open Profile
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : Motion E} {μ ν : Measure H4} {u v : E} {S T : Set H4}

structure ScalarLaws (M : Motion E) where
  μ : E → Measure H4
  finite : ∀ u, IsFiniteMeasure (μ u)
  law : ∀ u, Law M u (μ u)

attribute [instance] ScalarLaws.finite

namespace ScalarLaws
variable (a : ScalarLaws M)

def filterMap (hS : MeasurableSet S) : E →ₗ[ℂ] E where
  toFun u := (a.law u).cut hS
  map_add' := by
    intro u v
    apply ext_inner_right ℂ
    intro w
    rw [inner_add_left,(a.law (u+v)).symmetric (a.law w),
      (a.law u).symmetric (a.law w),(a.law v).symmetric (a.law w),inner_add_left]
  map_smul' := by
    intro c u
    apply ext_inner_right ℂ
    intro w
    rw [inner_smul_left,(a.law (c • u)).symmetric (a.law w),
      (a.law u).symmetric (a.law w),inner_smul_left]
    rfl

lemma contract (hS : MeasurableSet S) (u : E) : ‖a.filterMap hS u‖ ≤ 1 * ‖u‖ := by
  rw [one_mul]
  change ‖(a.law u).cut hS‖ ≤ ‖u‖
  suffices h : ‖(a.law u).cut hS‖ ^ 2 ≤ ‖u‖ ^ 2 from
    by nlinarith [norm_nonneg u]
  have he := (a.law u).cut_norm MeasurableSet.univ
  rw [(a.law u).cut_univ] at he
  rw [(a.law u).cut_norm,he]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ _))

open Classical in
def P (S : Set H4) : E →L[ℂ] E :=
  if hS : MeasurableSet S then (a.filterMap hS).mkContinuous 1 (a.contract hS) else 0

lemma P_apply (hS : MeasurableSet S) (u : E) :
    a.P S u = (a.law u).cut hS := by
  rw [P,dite_eq_left hS]
  rfl

lemma P_law [IsFiniteMeasure μ] (h : Law M u μ) (hS : MeasurableSet S) :
    a.P S u = h.cut hS := by
  have he := (a.law u).unique h
  subst μ
  exact a.P_apply hS u

lemma multiply (hS : MeasurableSet S) (hT : MeasurableSet T) (u : E) :
    a.P S (a.P T u) = a.P (S ∩ T) u := by
  rw [a.P_apply hT,a.P_law ((a.law u).restricted hT) hS,(a.law u).cut_inter,a.P_apply (hS.inter hT)]

def joint : Joint E where
  projection := a.P
  empty := ContinuousLinearMap.ext fun u =>
    (a.P_apply MeasurableSet.empty u).trans (a.law u).cut_empty
  univ := ContinuousLinearMap.ext fun u =>
    (a.P_apply MeasurableSet.univ u).trans (a.law u).cut_univ
  intersection := fun _ _ hS hT => ContinuousLinearMap.ext (a.multiply hS hT)
  selfAdjoint := by
    intro S hS
    apply ContinuousLinearMap.ext
    intro u
    apply ext_inner_right ℂ
    intro v
    rw [ContinuousLinearMap.adjoint_inner_left,a.P_apply hS,a.P_apply hS,
      (a.law u).symmetric (a.law v)]
  countablyAdditive := by
    intro R hr hd u
    simp_rw [a.P_apply (MeasurableSet.iUnion hr),fun i => a.P_apply (hr i) u]
    exact (a.law u).cut_sum R hr hd
  diagonal := a.μ
  finite := a.finite
  diagonalIdentity := by
    intro S hS u
    rw [a.P_apply hS,(a.law u).cut_diag]

end ScalarLaws

end TensorWightman.QFT.Last
end
end

section
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Last
open Profile
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : Motion E} {μ ν : Measure H4} {u v : E} {S T : Set H4}

lemma future_closed : IsClosed futureSet := by
  have h : mom ⁻¹' cone = futureSet := Set.ext fun p => mom_future p
  exact h ▸ closed_cone.preimage mom.continuous

omit [CompleteSpace E] in
lemma Law.atom [IsFiniteMeasure μ] (h : Law M u μ)
    (hu : ∀ x, M.shift x u = u) : μ {0} = μ univ := by
  let ν := μ univ • Measure.dirac (0:H4)
  have : IsFiniteMeasure ν := by
    constructor
    simp only [ν,Measure.smul_apply,smul_eq_mul,Measure.dirac_apply_of_mem (mem_univ _),mul_one]
    exact measure_lt_top _ _
  have he : μ = ν := by
    apply wave_unique
    intro x
    have hz : charFun μ x = charFun μ 0 := by rw [h,h,hu,hu]
    rw [hz]
    simp [ν,charFun,integral_smul_measure,Measure.real]
  calc
    _ = ν {0} := by rw [← he]
    _ = _ := by simp [ν,Measure.smul_apply]

namespace ScalarLaws
variable (a : ScalarLaws M) {D : Set E} {o : Vacuum.State E}

lemma mass (hS : MeasurableSet S) (u : E) :
    ‖a.P S u‖ ^ 2 = (a.μ u S).toReal := by
  rw [a.P_apply hS,(a.law u).cut_norm]

/-- Every compatible joint resolution has the same Borel projections. -/
theorem canonical (J : Joint E) (h : ∀ v, Law M v (J.diagonal v))
    (hS : MeasurableSet S) : J.projection S = a.P S := by
  have he (v : E) : ⟪v,J.projection S v⟫_ℂ = ⟪v,a.P S v⟫_ℂ := by
    rw [← J.diagonalIdentity _ hS,(h v).unique (a.law v),a.P_apply hS,(a.law v).cut_diag]
  have h' : (J.projection S).toLinearMap = (a.P S).toLinearMap := by
    apply (ext_inner_map _ _).mp
    intro u
    simpa only [inner_conj_symm] using! congrArg (starRingEnd ℂ) (he u)
  exact ContinuousLinearMap.ext (fun v => LinearMap.congr_fun h' v)

end ScalarLaws

end TensorWightman.QFT.Last
end
end

section
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Last
open Profile
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : Motion E} {μ ν : Measure H4} {u v : E} {S T : Set H4}
namespace Bochner
open scoped FourierTransform

namespace Regular
variable (h : Regular M u)

lemma total_bound :
    h.lawMeasure univ ≤ ENNReal.ofReal (coefficient M u 0).re := by
  rw [lawMeasure,h.positive.on_open isOpen_univ]
  apply iSup₂_le
  intro K _
  apply ENNReal.ofReal_le_ofReal
  apply ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp (h.average_limit 0))
  filter_upwards [expanding K.isCompact,eventually_gt_atTop (0:ℝ)] with R hK hR
  change cost h.L K ≤ (localAverage M u plate 0 R).re
  rw [← read_window _ _ _ _ hR,window_origin]
  exact h.positive.cost_le (a := dilate plate hR)
    ⟨fun p => plate_nonneg _,fun p hp => (hK p hp).ge⟩

instance finite (h : Regular M u) : IsFiniteMeasure h.lawMeasure :=
  ⟨h.total_bound.trans_lt ENNReal.ofReal_lt_top⟩

lemma mode_limit (x : H4) :
    Tendsto (fun R : ℝ => ∫ p, mode x p * (plate (R⁻¹ • p) : ℂ) ∂h.lawMeasure)
      atTop (𝓝 (charFun h.lawMeasure (scale x))) := by
  let G (R : ℝ) (p : H4) := mode x p * (plate (R⁻¹ • p) : ℂ)
  have hm : ∀ᶠ R in atTop, AEStronglyMeasurable (G R) h.lawMeasure := by
    filter_upwards with R
    exact ((smooth_mode x).continuous.mul
      (Complex.continuous_ofReal.comp (plate.cont.comp
        (show Continuous (fun p : H4 => R⁻¹ • p) by fun_prop)))).aestronglyMeasurable
  have hb : ∀ᶠ R in atTop, ∀ᵐ p ∂h.lawMeasure, ‖G R p‖ ≤ 1 := by
    filter_upwards with R
    filter_upwards with p
    dsimp only [G]
    rw [norm_mul,mode_norm,one_mul,Complex.norm_real,Real.norm_of_nonneg (plate_nonneg _)]
    exact plate_le _
  have hl : ∀ᵐ p ∂h.lawMeasure, Tendsto (fun R => G R p) atTop (𝓝 (wave (scale x) p)) := by
    filter_upwards with p
    apply tendsto_const_nhds.congr'
    filter_upwards [expanding (isCompact_singleton (x := p))] with R hR
    simp only [G,hR p (mem_singleton p),Complex.ofReal_one,mul_one,scale,wave_mode]
  exact tendsto_integral_filter_of_dominated_convergence _ hm hb (integrable_const _) hl

theorem bochner : Law M u h.lawMeasure := by
  intro y
  obtain ⟨x,rfl⟩ : ∃ x, scale x = y :=
    ⟨(2 * Real.pi)⁻¹ • y,smul_inv_smul₀ (by positivity : (2 * Real.pi) ≠ 0) y⟩
  apply tendsto_nhds_unique (h.mode_limit x)
  apply (h.average_limit x).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  rw [← read_window M u plate x hR,h.compact_eval _ (window_support _ _)]
  rfl

end Regular

def laws (h : ∀ u : E, Regular M u) : ScalarLaws M where
  μ v := (h v).lawMeasure
  finite v := (h v).finite
  law v := (h v).bochner

end Bochner
end TensorWightman.QFT.Last
end
end

section
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Last
open Profile
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : Motion E} {μ ν : Measure H4} {u v : E} {S T : Set H4}
namespace Bochner
open scoped FourierTransform

/-- Test the Fourier distribution of a translation coefficient in S.
The normalization matches the positive exponential in Last.charFun. -/
def SpectralZero (c : H4 → ℂ) (S : Set H4) : Prop :=
  ∀ f : Test, HasCompactSupport ⇑f → tsupport f ⊆ S →
    (∫ x, transform f x * c (scale x)) = 0

lemma compact_in_open {K : Set H4} (hk : IsCompact K) (hs : IsOpen S) (hu : K ⊆ S) :
    ∃ a : D, Covers a K ∧ tsupport (D.complex a) ⊆ S := by
  obtain ⟨V,hV,hkV,hVS,hc⟩ := exists_open_between_and_isCompact_closure hk hs hu
  obtain ⟨b,hb,hn,h₁,h₂⟩ :=
    D.separate hk.isClosed hV.isClosed_compl (disjoint_compl_right.mono_left hkV)
  have ht : support b ⊆ V := fun p hp => by
    by_contra h
    exact hp (h₂ p h)
  have hbk : HasCompactSupport b := hc.of_isClosed_subset isClosed_closure (closure_mono ht)
  let a : D := ⟨b,hb,hbk⟩
  refine ⟨a,⟨fun p => (hn p).1,fun p hp => (h₁ p hp).ge⟩,?_⟩
  have he : support (D.complex a) ⊆ support b := by
    intro p hp h
    exact hp (Complex.ofReal_eq_zero.mpr h)
  exact (closure_mono (he.trans ht)).trans hVS

namespace Regular
variable (h : Regular M u)

lemma spectral_zero (hz : h.lawMeasure S = 0) :
    SpectralZero (fun x => ⟪u,M.shift x u⟫_ℂ) S := by
  intro f hf ht
  change read M u f = 0
  rw [h.compact_eval _ hf]
  apply integral_eq_zero_of_ae
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz] with p hp
  exact image_eq_zero_of_notMem_tsupport (fun hv => hp (ht hv))

theorem spectral_zero_iff (hs : IsOpen S) :
    SpectralZero (fun x => ⟪u,M.shift x u⟫_ℂ) S ↔ h.lawMeasure S = 0 := by
  refine ⟨fun hz => ?_,h.spectral_zero⟩
  rw [lawMeasure,h.positive.on_open hs]
  apply le_antisymm _ bot_le
  refine iSup₂_le fun K hk => ?_
  obtain ⟨a,ha,ht⟩ := compact_in_open K.isCompact hs hk
  have he : read M u (D.complex a) = 0 := hz _ (complex_support a) ht
  have hh : h.L a = 0 := congrArg Complex.re he
  apply (ENNReal.ofReal_le_ofReal (h.positive.cost_le (K := K) ha)).trans
  simp [hh]

end Regular

end Bochner
end TensorWightman.QFT.Last
end
end

section
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Last
open Profile
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {M : Motion E} {μ ν : Measure H4} {u v : E} {S T : Set H4}
open Bochner

variable {I : Type} {a : I → E}

def Total (a : I → E) := Dense (Submodule.span ℂ (range a) : Set E)

lemma Total.test (hd : Total a) (u : E) (h : ∀ i, ⟪a i,u⟫_ℂ = 0) : u = 0 := by
  have he : ∀ v ∈ Submodule.span ℂ (range a), ⟪v,u⟫_ℂ = 0 := by
    intro v hv
    refine TensorWightman.span_induction (p := fun v => ⟪v,u⟫_ℂ = 0) hv ?_ ?_ ?_ ?_
    · rintro _ ⟨i,rfl⟩
      exact h i
    · simp
    · intro x y hx hy
      rw [inner_add_left,hx,hy,add_zero]
    · intro c x hx
      rw [inner_smul_left,hx,mul_zero]
  have hc : IsClosed {v : E | ⟪v,u⟫_ℂ = 0} :=
    isClosed_eq (continuous_id.inner continuous_const) continuous_const
  exact (inner_self_eq_zero (𝕜 := ℂ)).mp (closure_minimal he hc (hd u))

lemma Total.annihilates (hd : Total a) {P : E →L[ℂ] E} (h : ∀ i, P (a i) = 0) :
    P = 0 := by
  have he : Submodule.span ℂ (range a) ≤ LinearMap.ker P.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact h i
  have hc : IsClosed {v : E | P v = 0} := isClosed_eq P.continuous continuous_const
  exact ContinuousLinearMap.ext (fun v => closure_minimal (fun _ hx => he hx) hc (hd v))

lemma Motion.shift_norm (M : Motion E) (x : H4) (u : E) : ‖M.shift x u‖ = ‖u‖ :=
  M.unitary _ _

lemma Motion.shift_dist (M : Motion E) (x : H4) (u v : E) :
    dist (M.shift x u) (M.shift x v) = dist u v := by
  rw [dist_eq_norm,dist_eq_norm,← map_sub,M.shift_norm]

theorem regular_at_zero (h : ContinuousAt (fun x => ⟪u,M.shift x u⟫_ℂ) 0) :
    Regular M u := by
  apply continuous_iff_continuousAt.mpr
  intro y
  have hc : Tendsto (fun x => -x + y) (𝓝 y) (𝓝 0) := by
    simpa using! ((continuous_id.neg.add continuous_const).tendsto y :
      Tendsto (fun x : H4 => -x + y) (𝓝 y) (𝓝 (-y+y)))
  have ht := Complex.continuous_re.continuousAt.tendsto.comp (h.tendsto.comp hc)
  have h₀ : (⟪u,M.shift 0 u⟫_ℂ).re = ‖u‖ ^ 2 := by
    rw [M.shift_zero]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) u
  have hl := (((tendsto_const_nhds (x := ‖u‖^2)).sub (ht.const_mul 2)).add_const (‖u‖^2)).sqrt
  dsimp only [comp_def] at hl
  rw [h₀,show ‖u‖^2-2*‖u‖^2+‖u‖^2 = (0:ℝ) by ring,Real.sqrt_zero] at hl
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply hl.congr'
  filter_upwards with x
  rw [M.shift_add,← M.move_shift]
  change Real.sqrt (‖u‖^2 - 2*RCLike.re ⟪M.shift x u,M.shift y u⟫_ℂ + ‖u‖^2) = _
  conv_lhs =>
    enter [1,1,1]
    rw [← M.shift_norm x u]
  conv_lhs =>
    enter [1,2]
    rw [← M.shift_norm y u]
  rw [← norm_sub_sq (𝕜 := ℂ),Real.sqrt_sq (norm_nonneg _)]

lemma Total.regular (hd : Total a)
    (h : ∀ i, ContinuousAt (fun x => ⟪a i,M.shift x (a i)⟫_ℂ) 0) (u : E) :
    Regular M u := by
  have he (v : E) (hv : v ∈ Submodule.span ℂ (range a)) : Regular M v := by
    refine TensorWightman.span_induction (p := Regular M) hv ?_ ?_ ?_ ?_
    · rintro _ ⟨i,rfl⟩
      exact regular_at_zero (h i)
    · simp only [Regular,map_zero]
      exact continuous_const
    · intro x y hx hy
      simp only [Regular,map_add] at *
      exact hx.add hy
    · intro c x hx
      simp only [Regular,_root_.map_smul] at *
      exact continuous_const.smul hx
  apply continuous_iff_continuousAt.mpr
  intro x
  apply Metric.continuousAt_iff'.mpr
  intro ε hε
  obtain ⟨v,hv,hD⟩ := Metric.dense_iff.mp hd u (ε/3) (by positivity)
  have h₁ := Metric.mem_ball.mp hv
  filter_upwards [Metric.continuousAt_iff'.mp (he v hD).continuousAt (ε/3) (by positivity)] with y hy
  apply (dist_triangle4 _ (M.shift y v) (M.shift x v) _).trans_lt
  rw [M.shift_dist,M.shift_dist,dist_comm u v]
  linarith

end TensorWightman.QFT.Last
end
end

section
/-! A positive kernel construction for a set of arbitrary cardinality.
Reality of the diagonal already implies Hermitian symmetry. -/
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Reconstruction
open Profile Last Last.Bochner

variable {I : Type}

def form (K : I → I → ℂ) (f g : I →₀ ℂ) : ℂ :=
  f.sum fun i x => conj x * g.sum (fun j y => y * K i j)

def KernelPositive (K : I → I → ℂ) : Prop :=
  ∀ f, 0 ≤ (form K f f).re ∧ (form K f f).im = 0

variable (K : I → I → ℂ) (f g z : I →₀ ℂ)

lemma form_add_left : form K (f+g) z = form K f z + form K g z := by
  unfold form
  exact Finsupp.sum_add_index' (by simp) (by simp [add_mul])

lemma form_add_right : form K z (f+g) = form K z f + form K z g := by
  unfold form
  have he (i : I) : (f+g).sum (fun j y => y * K i j) =
      f.sum (fun j y => y * K i j) + g.sum (fun j y => y * K i j) :=
    Finsupp.sum_add_index' (by simp) (by simp [add_mul])
  simp only [he,mul_add,Finsupp.sum_add]

lemma form_smul_left (c : ℂ) : form K (c • f) g = conj c * form K f g := by
  unfold form
  rw [Finsupp.sum_smul_index (by simp)]
  simp only [map_mul,mul_assoc,Finsupp.sum,Finset.mul_sum]

lemma form_smul_right (c : ℂ) : form K f (c • g) = c * form K f g := by
  unfold form
  have he (i : I) : (c • g).sum (fun j y => y * K i j) =
      c * g.sum (fun j y => y * K i j) := by
    rw [Finsupp.sum_smul_index (by simp)]
    simp only [mul_assoc,Finsupp.sum,Finset.mul_sum]
  simp only [he]
  simp only [Finsupp.sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma form_single (i j : I) :
    form K (Finsupp.single i 1) (Finsupp.single j 1) = K i j := by
  simp [form,Finsupp.sum_single_index]

variable {K}

lemma KernelPositive.hermitian (h : KernelPositive K) :
    conj (form K g f) = form K f g := by
  have h₁ := (h (f + g)).2
  have h₂ := (h (f + Complex.I • g)).2
  simp only [form_add_left,form_add_right,form_smul_left,form_smul_right,Complex.conj_I,
    Complex.add_im,Complex.add_re,Complex.mul_im,Complex.neg_im,Complex.neg_re,Complex.I_re,Complex.I_im,
    Complex.mul_re] at h₁ h₂
  apply Complex.ext
  · rw [Complex.conj_re]
    linarith [(h f).2,(h g).2]
  · rw [Complex.conj_im]
    linarith [(h f).2,(h g).2]

@[instance_reducible] def KernelPositive.core (h : KernelPositive K) : PreInnerProductSpace.Core ℂ (I →₀ ℂ) where
  inner := form K
  conj_inner_symm f g := h.hermitian f g
  re_inner_nonneg f := (h f).1
  add_left := form_add_left K
  smul_left := form_smul_left K

end TensorWightman.QFT.Reconstruction
end
end

section
/-! Take the separated completion of the seminorm on formal finite
linear combinations. Distinct null representatives are identified
before any unbounded field is defined. -/
open Set Function Filter Topology
open scoped Real InnerProductSpace ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Reconstruction
open Profile Last Last.Bochner
open UniformSpace

variable {I : Type} {K : I → I → ℂ}

structure Cyclic (K : I → I → ℂ) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  ket : I → E
  total : Last.Total ket
  gram : ∀ i j, ⟪ket i,ket j⟫_ℂ = K i j

structure Realization (K : I → I → ℂ) where
  Space : Type
  [group : NormedAddCommGroup Space]
  [inner : InnerProductSpace ℂ Space]
  [complete : CompleteSpace Space]
  vectors : Cyclic K Space

attribute [instance] Realization.group Realization.inner Realization.complete

lemma singles_total {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (q : (I →₀ ℂ) →ₗ[ℂ] E) (hd : DenseRange q) :
    Last.Total (fun i => q (Finsupp.single i 1)) := by
  apply Dense.mono _ hd
  rintro _ ⟨f,rfl⟩
  let D := Submodule.span ℂ (range (fun i => q (Finsupp.single i 1)))
  change q f ∈ D
  refine Finsupp.induction_linear (motive := fun g => q g ∈ D) f ?_ ?_ ?_
  · change q 0 ∈ D
    rw [map_zero]
    exact D.zero_mem
  · intro f g hf hg
    rw [map_add]
    exact D.add_mem hf hg
  · intro i b
    have he : Finsupp.single i b = b • (Finsupp.single i 1 : I →₀ ℂ) := by
      rw [Finsupp.smul_single,smul_eq_mul,mul_one]
    rw [he,map_smul]
    exact D.smul_mem _ (Submodule.subset_span ⟨i,rfl⟩)

/-- Existence without any countability assumption on the indexing set. -/
def KernelPositive.realize (h : KernelPositive K) : Realization K := by
  letI : PreInnerProductSpace.Core ℂ (I →₀ ℂ) := h.core
  letI : SeminormedAddCommGroup (I →₀ ℂ) :=
    InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℂ)
  letI : InnerProductSpace ℂ (I →₀ ℂ) := InnerProductSpace.ofCore h.core
  let q : (I →₀ ℂ) →ₗ[ℂ] Completion (I →₀ ℂ) := Completion.toComplₗᵢ.toLinearMap
  refine { Space := Completion (I →₀ ℂ), vectors := ?_ }
  refine ⟨fun i => q (Finsupp.single i 1),singles_total q Completion.denseRange_coe,?_⟩
  intro i j
  exact (Completion.inner_coe (𝕜 := ℂ) (Finsupp.single i (1:ℂ)) (Finsupp.single j 1)).trans
    (form_single K i j)

theorem KernelPositive.exists_cyclic (h : KernelPositive K) :
    Nonempty (Realization K) := ⟨h.realize⟩

end TensorWightman.QFT.Reconstruction
end
end
