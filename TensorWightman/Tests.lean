module

public import TensorWightman.Boosts

@[expose] public section

/-! Covariant Schwartz tests and Euclidean rotation formulas. -/
section
open MeasureTheory Set Filter Topology Matrix
open scoped Real Matrix ComplexConjugate FourierTransform RealInnerProductSpace
noncomputable section
namespace TensorWightman.QFT.Tensor
open Profile Pairing Tube

abbrev P1 := Points 1

/-- One relative momentum, and the 2π-normalization of Mathlib's
inverse Fourier transform. -/
def only : P1 ≃L[ℝ] Four :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun p => p 0
    invFun := fun p _ => p
    left_inv := by intro p; funext i; rw [Subsingleton.elim i 0]
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

def scaleFreq : H4 ≃L[ℝ] H4 :=
  LinearEquiv.toContinuousLinearEquiv (LinearEquiv.smulOfUnit (Units.mk0 (2*π)⁻¹ (by positivity)))

def frequency (rev : Bool) : P1 ≃L[ℝ] H4 :=
  if rev then (only.trans coords).trans (scaleFreq.trans
    (LinearEquiv.toContinuousLinearEquiv (LinearEquiv.neg ℝ)))
  else (only.trans coords).trans scaleFreq

def event (rev : Bool) (v : H4) : Four := if rev then -coords.symm v else coords.symm v

lemma event_inner (rev : Bool) (v : H4) (p : P1) :
    2 * π * ⟪v,frequency rev p⟫ =
      (event rev v).1 * (p 0).1 + dot (event rev v).2 (p 0).2 := by
  have he : ⟪v,coords (p 0)⟫ = (coords.symm v).1 * (p 0).1 +
      dot (coords.symm v).2 (p 0).2 := by
    change ⟪v,(WithLp.toLp 2 ![(p 0).1,(p 0).2.1,(p 0).2.2.1,(p 0).2.2.2] : H4)⟫ =
      v 0 * (p 0).1 + dot (v 1,v 2,v 3) (p 0).2
    simp [PiLp.inner_apply,Fin.sum_univ_succ,dot]
    ring!
  have hf : 2 * π * ⟪v,(2 * π)⁻¹ • coords (p 0)⟫ = ⟪v,coords (p 0)⟫ := by
    rw [real_inner_smul_right,mul_inv_cancel_left₀ (by positivity : 2*π ≠ 0)]
  cases rev
  · exact hf.trans he
  · change 2 * π * ⟪v,-((2 * π)⁻¹ • coords (p 0))⟫ =
      (-(coords.symm v).1) * (p 0).1 + dot (-(coords.symm v).2) (p 0).2
    rw [inner_neg_right,mul_neg,hf,he,dot_neg']
    ring

/-- This real-time test transform uses the sign of the separation.
It contains no reference to a continued correlation function. -/
def transform (rev : Bool) (φ : SchwartzMap H4 ℂ) : RawTest 1 :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (frequency rev) ((FourierTransform.fourierCLE ℂ (SchwartzMap _ ℂ)).symm φ)

lemma transform_apply (rev : Bool) (φ : SchwartzMap H4 ℂ) (p : P1) :
    (∫ v, φ v * Complex.exp (Residual.waves (frequency rev) v p)) = transform rev φ p := by
  change _ = (FourierTransform.fourierCLE ℂ (SchwartzMap _ ℂ)).symm φ (frequency rev p)
  rw [FourierTransform.fourierCLE_symm_apply,SchwartzMap.fourierInv_coe,Real.fourierInv_eq']
  apply integral_congr_ae
  filter_upwards with v
  rw [Residual.waves_apply,smul_eq_mul,mul_comm]

/-- Ordinary spacelike commutativity of the real vacuum two-point
distribution, written in the single relative-coordinate variable. -/
def Spacelike (v : H4) : Prop := mink (coords.symm v) (coords.symm v) < 0

end TensorWightman.QFT.Tensor
end
end

section
open MeasureTheory Set Filter Topology Matrix
open scoped Real Matrix
noncomputable section
namespace TensorWightman.QFT.Tensor
open Profile Pairing Tube

def longitudinal (d : Axis) (v : Space3) : ℝ := dot d.e v

end TensorWightman.QFT.Tensor
end
end

section
open MeasureTheory Set Filter Topology Matrix Metric
open scoped Real Matrix
noncomputable section
namespace TensorWightman.QFT.Tensor
open Profile Pairing Tube

section Averaging
variable {U : Set H4} {x : H4} {f g : ℝ → H4 → ℂ}

def smoothBump (p : ContDiffBump x) : SchwartzMap H4 ℂ :=
  testOfCompact (Complex.ofReal ∘ p.normed volume)
    (Complex.ofRealCLM.contDiff.comp p.contDiff_normed)
    (p.hasCompactSupport_normed.comp_left Complex.ofReal_zero)

lemma bump_support (p : ContDiffBump x) :
    tsupport (smoothBump p) ⊆ tsupport (p.normed volume) := by
  apply closure_mono
  intro y hy
  change (↑(p.normed volume y) : ℂ) ≠ 0 at hy
  exact fun h => hy (by rw [h,Complex.ofReal_zero])

lemma test_integrable (p : ContDiffBump x) (hp : tsupport (p.normed volume) ⊆ U)
    (hf : ∀ y ∈ U, ∀ s : ℝ, ContinuousAt (Function.uncurry f) (s,y)) (s : ℝ) :
    Integrable (fun y => smoothBump p y * f s y) := by
  have hc : Continuous (fun y => smoothBump p y * f s y) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    by_cases h : y ∈ tsupport (smoothBump p)
    · exact (smoothBump p).continuous.continuousAt.mul
        ((hf y (hp (bump_support p h)) s).comp (f := fun v => (s,v))
          (continuous_const.prodMk continuous_id).continuousAt)
    apply (continuousAt_const (y := (0:ℂ))).congr
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with z hz
    simp [hz]
  have hc' : HasCompactSupport (⇑(smoothBump p)) :=
    HasCompactSupport.of_support_subset_isCompact (p.hasCompactSupport_normed (μ := volume))
      ((subset_tsupport _).trans (bump_support p))
  exact hc.integrable_of_hasCompactSupport (hc'.mul_right (f' := f s))

lemma bump_error (p : ContDiffBump x) (hp : tsupport (p.normed volume) ⊆ U)
    (hf : ∀ y ∈ U, ∀ s : ℝ, ContinuousAt (Function.uncurry f) (s,y))
    {s : ℝ} {a : ℂ} {ε : ℝ}
    (he : ∀ y ∈ tsupport (p.normed volume), dist (f s y) a < ε) :
    dist (∫ y, smoothBump p y * f s y) a ≤ ε := by
  have hI : Integrable (p.normed volume) (volume : Measure H4) :=
    (p.contDiff_normed (n := ⊤)).continuous.integrable_of_hasCompactSupport p.hasCompactSupport_normed
  have hA : (∫ y, p.normed volume y • a) = a := by rw [integral_smul_const,p.integral_normed,one_smul]
  have hε : (∫ y, p.normed volume y * ε) = ε := by rw [integral_mul_const,p.integral_normed,one_mul]
  rw [dist_eq_norm]
  conv_lhs => arg 1; rhs; rw [← hA]
  rw [← integral_sub (test_integrable p hp hf s) (hI.smul_const a),← hε]
  apply norm_integral_le_of_norm_le (hI.mul_const ε)
  filter_upwards with y
  change ‖(↑(p.normed volume y) : ℂ) * f s y - p.normed volume y • a‖ ≤ _
  by_cases hy : p.normed volume y = 0
  · simp [hy]
  rw [← smul_eq_mul,Complex.coe_smul,← smul_sub,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (p.nonneg_normed _),← dist_eq_norm]
  exact mul_le_mul_of_nonneg_left (he y (subset_tsupport _ hy)).le (p.nonneg_normed _)

end Averaging

end TensorWightman.QFT.Tensor
end
end

section
open Set Filter Topology
open scoped Real ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Fields
open Profile Pairing
open Tube (RawTest positive Points)

variable {Tag : Type} {r : Tag → ℕ}

abbrev Args (r : Tag → ℕ) := Σ a, Fin (r a) → Pol.Vec
abbrev Index (r : Tag → ℕ) := Σ a, Fin (r a) → Fin 4

def weight (u : Args r) (a : Fin (r u.1) → Fin 4) := ∏ k, u.2 k (a k)

def act (g : Pol.Vec → Pol.Vec) (u : Args r) : Args r := ⟨u.1,fun k => g (u.2 k)⟩
def boost (d : Axis) (z : ℂ) : Args r → Args r := act (Pol.lor d z)
def realBoost (d : Axis) (a : ℝ) : Args r → Args r := act (Pol.realLor d a)
def turn (d : Axis) (θ : ℝ) : Args r → Args r := act (Pol.turn d θ)
def wick : Args r → Args r := act Pol.wick
def T : Args r → Args r := act Pol.T
def X (d : Axis) : Args r → Args r := act (Pol.X d)
def adj : Args r → Args r := act Pol.adj

def basis (a : Index r) : Args r := ⟨a.1,fun k l => if l = a.2 k then 1 else 0⟩

lemma basis_weight (a : Index r) (b : Fin (r a.1) → Fin 4) :
    weight (basis a) b = if a.2 = b then 1 else 0 := by
  by_cases h : a.2 = b
  · simp [weight,basis,h]
  rw [ite_eq_right h]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  exact ite_eq_right (Ne.symm hi)

lemma boost_real (d : Axis) (a : ℝ) (u : Args r) :
    boost d a u = realBoost d a u := by
  simp [boost,act,realBoost,Pol.real_lor]

lemma wick_turn (d : Axis) (θ : ℝ) (u : Args r) :
    boost d (θ * Complex.I) (wick u) = wick (turn d θ u) := by
  simp [boost,act,wick,turn,Pol.wick_turn]

lemma weight_diff (d : Axis) (u : Args r) (a : Fin (r u.1) → Fin 4) :
    Differentiable ℂ (fun z => weight (boost d z u) a) := by
  exact Differentiable.fun_finsetProd (u := Finset.univ) (f := fun k z => Pol.lor d z (u.2 k) (a k))
    (fun k _ => Pol.lor_diff d (u.2 k) (a k))

def unitVec (k : Fin 4) : Pol.Vec := fun l => if l = k then 1 else 0

def LinearAction (g : Pol.Vec → Pol.Vec) : Prop :=
  ∀ u : Pol.Vec, ∀ l : Fin 4, g u l = ∑ k, u k * g (unitVec k) l

lemma expand_lor (d : Axis) (a : ℝ) : LinearAction (Pol.realLor d a) := by
  intro u l
  simp only [Fin.sum_univ_four,Pol.realLor,Pol.changePlane,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul,Pol.proj]
  have h : u l = ∑ k, u k * unitVec k l := by simp [unitVec]
  rw [h,Fin.sum_univ_four]
  simp [unitVec,-mul_ite]
  ring

lemma expand_weight {g : Pol.Vec → Pol.Vec} (hg : LinearAction g) (u : Args r)
    (b : Fin (r u.1) → Fin 4) :
    weight (act g u) b = ∑ a : Fin (r u.1) → Fin 4,
      weight u a * weight (act g (basis (r := r) ⟨u.1,a⟩)) b := by
  change (∏ k, g (u.2 k) (b k)) = _
  conv_lhs => arg 2; ext k; rw [hg]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.prod_mul_distrib]
  rfl

lemma reflected (d : Axis) (u : Args r) :
    adj (wick u) = wick (T (adj u)) ∧
    turn d (π/2) (T (adj u)) = X d (adj (turn d (π/2) u)) ∧
    T (X d u) = X d (T u) ∧ T (T u) = u ∧ X d (X d u) = u := by
  simp [act,adj,wick,T,X,turn,Pol.adj_wick,Pol.turn_reflect,Pol.turn_adjoint,
    Pol.reflection_comm,Pol.reflection_time,Pol.reflection_axis]

end TensorWightman.QFT.Fields
end
end

section
open Set Filter Topology
open scoped Real
noncomputable section
namespace TensorWightman.QFT.Pair
open Profile Pairing
open Tube (RawTest positive Points)
open Tensor (longitudinal)

def single (q : Four) : Points 1 := fun _ => q

def rotate (d : Axis) (θ : ℝ) : Four →L[ℝ] Four :=
  LinearMap.toContinuousLinearMap {
    toFun := fun q => d.rotate (single q) θ 0
    map_add' := by
      intro q p
      apply Prod.ext
      · simp only [Axis.rotate_time,single,Prod.fst_add,Prod.snd_add,dot_add']
        ring
      · simp only [Axis.rotate_space,single,Prod.snd_add,Prod.fst_add,dot_add',mul_add,
          add_sub_add_comm,add_smul]
        abel
    map_smul' := by
      intro a q
      apply Prod.ext
      · simp only [RingHom.id_apply,Axis.rotate_time,single,Prod.smul_fst,Prod.smul_snd,
          smul_eq_mul,dot_scale']
        ring
      · simp only [RingHom.id_apply,Axis.rotate_space,single,Prod.smul_fst,Prod.smul_snd,
          smul_eq_mul,dot_scale',smul_add,smul_smul]
        congr 2
        ring }

lemma rotate_time (d : Axis) (θ : ℝ) (q : Four) :
    (rotate d θ q).1 = Real.cos θ * q.1 + Real.sin θ * longitudinal d q.2 :=
  d.rotate_time (single q) θ 0

lemma rotate_space (d : Axis) (θ : ℝ) (q : Four) :
    (rotate d θ q).2 = q.2 + ((Real.cos θ - 1) * longitudinal d q.2 -
      Real.sin θ * q.1) • d.e := d.rotate_space (single q) θ 0

lemma rotate_long (d : Axis) (θ : ℝ) (q : Four) :
    longitudinal d (rotate d θ q).2 =
      Real.cos θ * longitudinal d q.2 - Real.sin θ * q.1 := by
  rw [rotate_space]
  simp only [longitudinal,dot_add',dot_scale',d.unit]
  ring

lemma rotate_add (d : Axis) (a b : ℝ) (q : Four) :
    rotate d a (rotate d b q) = rotate d (a+b) q := by
  apply Prod.ext
  · rw [rotate_time,rotate_time,rotate_long,rotate_time,Real.cos_add,Real.sin_add]
    ring
  · rw [rotate_space,rotate_long,rotate_time,rotate_space,rotate_space,
      Real.cos_add,Real.sin_add,add_assoc,← add_smul]
    congr 2
    ring

lemma rotate_zero (d : Axis) (q : Four) : rotate d 0 q = q := by
  apply Prod.ext <;> simp [rotate_time,rotate_space]

end TensorWightman.QFT.Pair
end
end

section
open Set Filter Topology
open scoped Real
noncomputable section

namespace TensorWightman.QFT.Fields
open Profile
variable {Tag : Type} {r : Tag → ℕ}

lemma turn_sum (d : Axis) (a b : ℝ) (i : Args r) :
    turn d a (turn d b i) = turn d (a+b) i := by simp [turn,act,Pol.turn_add]
lemma turn_zero (d : Axis) (i : Args r) : turn d 0 i = i := by simp [turn,act,Pol.turn_zero]

end TensorWightman.QFT.Fields
end
end

section
open Set Filter Topology
open scoped Real
noncomputable section
namespace TensorWightman.QFT.Pair
open Profile Pairing
open Tube (RawTest positive Points)
open Tensor (longitudinal)

theorem ordered_analytic {n : ℕ} (W : Dist n) :
    AnalyticOnNhd ℝ (value W) (positive n) := by
  intro y hy
  have hh := Joint.analytic W _ (Cone.damping hy)
  exact (hh.restrictScalars (𝕜 := ℝ)).comp ((Cone.exponent n).analyticAt y)

end TensorWightman.QFT.Pair

end
end

section
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal
noncomputable section
namespace TensorWightman.QFT.Growth
open Profile SchwartzIntegral
open Modulation (Test)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {P : PVM E} {A : Action E}

def shrink (r : ℝ) := r⁻¹ • ContinuousLinearMap.id ℝ Four
lemma shrink_norm {r : ℝ} (hr : 1 ≤ r) (p : Four) :
    ‖shrink r p‖ = r⁻¹ * ‖p‖ := by
  change ‖r⁻¹ • p‖ = _
  rw [norm_smul,Real.norm_of_nonneg (by positivity)]

lemma estimate (f : Test) {r : ℝ} (hr : 1 ≤ r) (k j : ℕ) (p : Four) :
    ‖p‖^k * ‖iteratedFDeriv ℝ j (⇑f ∘ shrink r) p‖ ≤ r^k * sn k j f := by
  have hp : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hs : ‖shrink r‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [shrink_norm hr]
    exact mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hr) (norm_nonneg _)
  rw [(shrink r).iteratedFDeriv_comp_right (f := ⇑f) f.smooth' p (mod_cast le_top)]
  have he : ‖p‖^k = r^k * ‖shrink r p‖^k := by
    rw [← mul_pow,shrink_norm hr,mul_inv_cancel_left₀ hp.ne']
  rw [he,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans _ (SchwartzMap.le_seminorm ℂ k j f (shrink r p))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hs)

def inflate (f : Test) {r : ℝ} (hr : 1 ≤ r) : Test where
  toFun := ⇑f ∘ shrink r
  smooth' := f.smooth'.comp (shrink r).contDiff
  decay' := fun k j => ⟨_,estimate f hr k j⟩

lemma exists_cut {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] (r : ℝ) :
    ∃ f : SchwartzMap Y ℂ, ∀ x, ‖x‖ ≤ r → f x = 1 := by
  let c : ContDiffBump (0 : Y) := ⟨|r|+1,|r|+2,by positivity,by linarith⟩
  refine ⟨testOfCompact (Complex.ofRealCLM ∘ c) (Complex.ofRealCLM.contDiff.comp c.contDiff)
    (c.hasCompactSupport.comp_left (map_zero Complex.ofRealCLM)),?_⟩
  intro x hx
  change ↑(c x) = (1:ℂ)
  have hy : x ∈ Metric.closedBall 0 c.rIn := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact hx.trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  rw [c.one_of_mem_closedBall hy,Complex.ofReal_one]

variable (F : P.Family)

def radius (n : ℕ) : ℝ := 2^n
lemma radius_ge (n : ℕ) : 1 ≤ radius n := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
lemma radius_pos (n : ℕ) : 0 < radius n := zero_lt_one.trans_le (radius_ge n)

variable {D : Test →L[ℂ] E}

end TensorWightman.QFT.Growth
end
end

section
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Corr
open Profile SchwartzIntegral
open Modulation (Test)
open Tensor (P1 only)
open Tube (RawTest)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {P : PVM E} {A : Action E}

def down : Four ≃L[ℝ] P1 :=
  (LinearEquiv.toContinuousLinearEquiv {
    toFun := fun p : Four => (p.1,-p.2)
    invFun := fun p : Four => (p.1,-p.2)
    left_inv := by intro p; simp
    right_inv := by intro p; simp
    map_add' := by intro p q; simp [add_comm]
    map_smul' := by intro r p; simp }).trans only.symm

lemma down_apply (p : Four) (i : Fin 1) : down p i = (p.1,-p.2) := rfl

lemma down_future {p : Four} (h : p ∈ cone) : down p ∈ causal 1 := by
  intro i
  refine ⟨h.1,?_⟩
  have h' : 0 ≤ mink p p := h.2
  simpa [down_apply,mink,Pairing.dot] using! h'

def onMom : RawTest 1 →L[ℂ] Test := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ down
def onCov : Test →L[ℂ] RawTest 1 := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ down.symm
lemma onMom_apply (f : RawTest 1) (p : Four) : onMom f p = f (down p) := rfl
lemma onCov_apply (f : Test) (p : P1) : onCov f p = f (down.symm p) := rfl
lemma onCov_down (f : Test) (p : Four) : onCov f (down p) = f p := by
  rw [onCov_apply,down.symm_apply_apply]

variable (F : P.Family) (D G : Test →L[ℂ] E)

variable {D G}

variable {F}

end TensorWightman.QFT.Corr
end
end

section
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Corr
open Profile
open Modulation (Test)
open Tensor (P1 only)
open Tube (RawTest)
open Fields (Index Args basis weight)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {I Tag : Type} {r : Tag → ℕ} {s : Spectral E}

lemma down_lift (d : Axis) (a : ℝ) (p : Four) :
    d.lift 1 a (down p) = down (boost (-d.param a) p) := by
  funext i
  simp only [Axis.lift_apply,down_apply,boost,γ_neg,dot_neg',dot_neg'',smul_neg,
    neg_add,neg_neg]

def reframe (d : Axis) (a : ℝ) (u : Test) := onMom (pull (d.lift 1 a) (onCov u))
lemma reframe_apply (d : Axis) (a : ℝ) (u : Test) (p : Four) :
    reframe d a u p = u (boost (-d.param a) p) := by
  change onCov u (d.lift 1 a (down p)) = _
  rw [down_lift,onCov_down]

end TensorWightman.QFT.Corr
end
end

section
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Corr
open Profile
open Modulation (Test)
open Tensor (P1 only)
open Tube (RawTest)
open Fields (Index Args basis weight)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {I Tag : Type} {r : Tag → ℕ} {s : Spectral E}

open Tensor (smoothBump transform Spacelike)
abbrev SpaceTest := SchwartzMap H4 ℂ
def freq : Four ≃L[ℝ] H4 := down.trans (Tensor.frequency false)

def forward : SpaceTest →L[ℂ] Test :=
  (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ freq).comp
    (FourierTransform.fourierCLE ℂ (SchwartzMap _ ℂ)).symm.toContinuousLinearMap

def fromMom : Test →L[ℂ] SpaceTest :=
  (FourierTransform.fourierCLE ℂ (SchwartzMap _ ℂ)).toContinuousLinearMap.comp
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ freq.symm)

lemma left (f : Test) : forward (fromMom f) = f := by
  let g := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ freq.symm f
  ext p
  change (FourierTransform.fourierCLE ℂ (SchwartzMap _ ℂ)).symm ((FourierTransform.fourierCLE ℂ (SchwartzMap _ ℂ)) g) (freq p) = f p
  rw [ContinuousLinearEquiv.symm_apply_apply]
  change f (freq.symm (freq p)) = _
  rw [freq.symm_apply_apply]

lemma right (f : SpaceTest) : fromMom (forward f) = f := by
  have he : SchwartzMap.compCLMOfContinuousLinearEquiv ℂ freq.symm (forward f) =
      (FourierTransform.fourierCLE ℂ (SchwartzMap _ ℂ)).symm f := by
    ext v
    change (FourierTransform.fourierCLE ℂ (SchwartzMap _ ℂ)).symm f (freq (freq.symm v)) = _
    rw [freq.apply_symm_apply]
  change (FourierTransform.fourierCLE ℂ (SchwartzMap _ ℂ))
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ freq.symm (forward f)) = f
  rw [he,ContinuousLinearEquiv.apply_symm_apply]

def adj (f : SpaceTest) : SpaceTest where
  toFun := Complex.conjLIE ∘ f
  smooth' := Complex.conjCLE.contDiff.comp f.smooth'
  decay' k j := by
    refine ⟨SchwartzMap.seminorm ℂ k j f,fun x => ?_⟩
    rw [Complex.conjLIE.norm_iteratedFDeriv_comp_left]
    exact SchwartzMap.le_seminorm ℂ k j f x

lemma adj_apply (f : SpaceTest) (x : H4) : adj f x = conj (f x) := rfl
lemma adj_involutive (f : SpaceTest) : adj (adj f) = f := by
  ext x
  rw [adj_apply,adj_apply,starRingEnd_self_apply]

lemma wave (rev : Bool) (p : Four) (x : H4) :
    Complex.exp (Residual.waves (Tensor.frequency rev) x (down p)) =
      character (Tensor.event rev x) p := by
  rw [Residual.waves_apply,Tensor.event_inner,down_apply,dot_neg'',character,mink,sub_eq_add_neg]

lemma real_apply (rev : Bool) (f : SpaceTest) (p : Four) :
    transform rev f (down p) = ∫ x, f x * character (Tensor.event rev x) p := by
  rw [← Tensor.transform_apply]
  simp only [wave]

lemma forward_apply (f : SpaceTest) (p : Four) :
    forward f p = ∫ x, f x * character (coords.symm x) p :=
  real_apply false f p

lemma neg_character (q p : Four) : character (-q) p = conj (character q p) := by
  rw [character,character,← Complex.exp_conj]
  simp [mink,dot_neg']
  congr 1
  ring

lemma continuous_wave (p : Four) : Continuous (fun x : H4 => character (coords.symm x) p) := by
  unfold character mink Pairing.dot
  fun_prop

def Separated (f g : SpaceTest) := ∀ x ∈ tsupport f, ∀ y ∈ tsupport g, Spacelike (x-y)

lemma open_space : IsOpen {v | Spacelike v} := by
  refine isOpen_lt (f := fun v : H4 => mink (coords.symm v) (coords.symm v))
    (g := fun _ => 0) ?_ continuous_const
  unfold mink Pairing.dot
  fun_prop

end TensorWightman.QFT.Corr
end
end

section
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Corr
open Profile
open Modulation (Test)
open Tensor (P1 only)
open Tube (RawTest)
open Fields (Index Args basis weight)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {I Tag : Type} {r : Tag → ℕ} {s : Spectral E}
open Tensor (transform Spacelike)

lemma character_add (q v p : Four) : character (q+v) p = character q p * character v p := by
  rw [character,character,character,← Complex.exp_add,← add_mul,← Complex.ofReal_add]
  simp only [mink,Prod.fst_add,Prod.snd_add,dot_swap _ p.2,dot_add']
  ring_nf

/-- A test translated by q has a positive translation phase. -/
theorem transform_translate (q : Four) {f g : SpaceTest}
    (hg : ∀ x, g (x + coords q) = f x) (p : Four) :
    forward g p = character q p * forward f p := by
  rw [forward_apply,forward_apply,← integral_add_right_eq_self _ (coords q),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [hg,map_add,coords.symm_apply_apply,character_add]
  ring

def eventB (b : Space3) : H4 →L[ℝ] H4 :=
  coords.toContinuousLinearMap.comp ((B b).comp coords.symm.toContinuousLinearMap)

lemma eventB_apply (b : Space3) (x : H4) :
    eventB b x = coords (boost b (coords.symm x)) := rfl
lemma eventB_det (b : Space3) : LinearMap.det (eventB b).toLinearMap = 1 :=
  (LinearMap.det_conj (B b).toLinearMap coords.toLinearEquiv).trans (det_boost b)

lemma eventB_map (b : Space3) : Measure.map (eventB b) volume = volume := by
  have h : LinearMap.det (eventB b).toLinearMap ≠ 0 := (eventB_det b).trans_ne one_ne_zero
  change Measure.map (eventB b).toLinearMap volume = _
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume h,eventB_det]
  simp

lemma character_boost (b : Space3) (q p : Four) :
    character (boost b q) p = character q (boost (-b) p) := by
  rw [character,character,dual_boost,neg_neg]

lemma transform_boost (b : Space3) {f g : SpaceTest}
    (hg : ∀ x, g (eventB b x) = f x) (p : Four) :
    forward g p = forward f (boost (-b) p) := by
  have hm := (g.continuous.mul (continuous_wave p)).aestronglyMeasurable
    (μ := Measure.map (eventB b) volume)
  rw [forward_apply,forward_apply]
  have he := integral_map (eventB b).continuous.measurable.aemeasurable hm
  rw [eventB_map] at he
  simp only [Pi.mul_apply] at he
  rw [he]
  apply integral_congr_ae
  filter_upwards with x
  rw [hg,eventB_apply,coords.symm_apply_apply,character_boost]

end TensorWightman.QFT.Corr
end
end

section
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Corr
open Profile
open Modulation (Test)
open Tensor (P1 only)
open Tube (RawTest)
open Fields (Index Args basis weight)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {I Tag : Type} {r : Tag → ℕ} {s : Spectral E}
open Tensor (transform Spacelike)

open Pairing
def rt (x : Four) : Four := (-x.1,x.2)
def rx (d : Axis) (x : Four) : Four := (x.1,x.2 - (2 * dot d.e x.2) • d.e)
def oneTest (x : Four) := euclideanTest (Pair.single x)

lemma one_value {x : Four} (h : 0 < x.1) {p : Four} (hp : p ∈ cone) :
    oneTest x (down p) = Complex.exp (Cone.exponent 1 (Pair.single x) (down p)) :=
  (Residual.packet_near (Cone.damping (y := Pair.single x) (fun _ => h))
    (causal_sub 1 (down_future hp))).eq_of_nhds

lemma rt_exp (x y : Four) (p : P1) :
    Cone.exponent 1 (Pair.single (y - rt x)) p =
      conj (Cone.exponent 1 (Pair.single x) p) + Cone.exponent 1 (Pair.single y) p := by
  apply Complex.ext
  · simp [Cone.exponent_re,Cone.temporal,Pair.single,rt]
    ring
  · simp [Cone.exponent_im,Cone.positional,Pair.single,rt,dot]
    ring

def quarter (d : Axis) := Pair.rotate d (π/2)
lemma quarter_time (d : Axis) (x : Four) : (quarter d x).1 = dot d.e x.2 := by
  simp [quarter,Pair.rotate_time,Tensor.longitudinal]

lemma rx_dot (d : Axis) (x : Four) : dot d.e (rx d x).2 = -dot d.e x.2 := by
  simp only [rx,sub_eq_add_neg,dot_add',dot_neg'',dot_scale',d.unit]
  ring

lemma quarter_rx (d : Axis) (x : Four) : quarter d (rx d x) = rt (quarter d x) := by
  apply Prod.ext
  · exact (quarter_time d _).trans ((rx_dot d x).trans (congrArg Neg.neg (quarter_time d x).symm))
  · change _ = (quarter d x).2
    simp only [quarter,Pair.rotate_space,Tensor.longitudinal,rx_dot,Real.cos_pi_div_two]
    simp only [rx,sub_eq_add_neg,← neg_smul,add_assoc,← add_smul]
    congr 2
    ring

def toTime (d : Axis) (i : Args r) := Fields.turn d (-(π/2)) i
lemma toTime_inv (d : Axis) (i : Args r) : Fields.turn d (π/2) (toTime d i) = i := by
  rw [toTime,Fields.turn_sum,add_neg_cancel,Fields.turn_zero]

def Positive (K : I → I → ℂ) :=
  ∀ (S : Finset I) (c : I → ℂ), ∃ b : ℝ, 0 ≤ b ∧
    (∑ i ∈ S, ∑ j ∈ S, conj (c i) * c j * K i j) = (b : ℂ)

omit [CompleteSpace E] in
theorem gram (v : I → E) {K : I → I → ℂ} (h : ∀ i j, K i j = ⟪v i,v j⟫_ℂ) :
    Positive K := by
  intro S c
  let w := ∑ i ∈ S, c i • v i
  refine ⟨‖w‖^2,sq_nonneg _,?_⟩
  have e : ⟪w,w⟫_ℂ = ↑(‖w‖^2 : ℝ) := by
    rw [inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]
    rfl
  rw [← e]
  dsimp only [w]
  rw [sum_inner]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_sum]
  simp only [inner_smul_left,inner_smul_right,h,mul_assoc,mul_left_comm]

end TensorWightman.QFT.Corr
end
end
