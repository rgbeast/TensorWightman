module

public import TensorWightman.Translation
public import TensorWightman.Tubes
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section

/-! Analytic families, rapidities and polarization transformations. -/
section
open Set Filter Topology Metric MeasureTheory
open scoped Real NNReal
noncomputable section
namespace TensorWightman.QFT.Joint
open Residual
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {A : Set P} {L K : Form P}

def times (W : Functional P) : {n : ℕ} → (Fin n → Form P) → Functional P
  | 0, _ => W
  | n+1, v => partialD (v 0) (times W (n := n) (fun j => v j.succ))

def weighted : {n : ℕ} → (Fin n → Form P) → SchwartzMap P ℂ → SchwartzMap P ℂ
  | 0, _, f => f
  | n+1, v, f => weighted (n := n) (fun j => v j.succ) (mult (v 0) f)

lemma times_apply {n : ℕ} (W : Functional P) (v : Fin n → Form P) (f : SchwartzMap P ℂ) :
    times W v f = W (weighted v f) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => exact ih (fun j => v j.succ) (mult (v 0) f)

lemma weighted_apply {n : ℕ} (v : Fin n → Form P) (f : SchwartzMap P ℂ) (p : P) :
    weighted v f p = f p * ∏ i, v i p := by
  induction n generalizing f with
  | zero => simp [weighted]
  | succ n ih => rw [weighted,ih,mult_apply,Fin.prod_univ_succ,mul_assoc]

lemma weighted_update {n : ℕ} [DecidableEq (Fin n)] (v : Fin n → Form P)
    (f : SchwartzMap P ℂ) (p : P) (i : Fin n) (x : Form P) :
    weighted (Function.update v i x) f p =
      f p * (x p * ∏ k ∈ Finset.univ \ {i}, v k p) := by
  rw [weighted_apply]
  have he := Function.comp_update (fun K : Form P => K p) v i x
  simp only [Function.comp_def] at he
  rw [he,Finset.prod_update_of_mem (Finset.mem_univ i)]

def mixed (W : Functional P) (f : SchwartzMap P ℂ) (n : ℕ) :
    MultilinearMap ℂ (fun _ : Fin n => Form P) ℂ where
  toFun v := times W v f
  map_update_add' := by
    intro _ v i x y
    rw [times_apply,times_apply,times_apply,← map_add]
    congr 1
    apply SchwartzMap.ext
    intro p
    rw [add_apply,weighted_update,weighted_update,weighted_update,
      add_apply,add_mul,mul_add]
  map_update_smul' := by
    intro _ v i a x
    rw [times_apply,times_apply,← _root_.map_smul]
    congr 1
    apply SchwartzMap.ext
    intro p
    rw [smul_apply,weighted_update,weighted_update,smul_apply,
      smul_eq_mul,smul_eq_mul]
    ring

variable [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
    {C R : ℝ}

/-- One step consumes a ball of radius d in the space of complex
forms. The estimate concerns arbitrary mixed directions, not just
the diagonal of a multilinear form. -/
theorem mixed_estimate (W : Functional P) {d : ℝ} (hd : 0 < d)
    (n : ℕ) (hu : closedBall L (n*d) ⊆ Residual.interior A)
    (hb : ∀ u ∈ closedBall L (n*d), ‖W (packet A u)‖ ≤ C) (v : Fin n → Form P) :
    ‖times W v (packet A L)‖ ≤ C / d^n * ∏ i, ‖v i‖ := by
  induction n generalizing L with
  | zero =>
    simpa only [times,pow_zero,div_one,Finset.univ_eq_empty,Finset.prod_empty,mul_one] using!
      hb L (mem_closedBall_self (by simp))
  | succ n ih =>
    let v' : Fin n → Form P := fun i => v i.succ
    have hs (u : Form P) (hu' : u ∈ closedBall L d) :
        closedBall u (n * d) ⊆ closedBall L (↑(n+1) * d) := by
      apply closedBall_subset_closedBall'
      rw [mem_closedBall] at hu'
      push_cast
      linarith
    have hu' : closedBall L d ⊆ Residual.interior A :=
      (closedBall_subset_closedBall (by push_cast; nlinarith [(Nat.cast_nonneg (α := ℝ) n)])).trans hu
    have hh := partial_bound (M := C / d^n * ∏ i, ‖v' i‖) (times W v') hd hu'
      (fun u h => ih (fun _ hp => hu (hs u h hp)) (fun p hp =>
        hb p (hs u h hp)) v') (v 0)
    rw [times,Fin.prod_univ_succ,pow_succ]
    convert hh using 1
    dsimp only [v']
    ring

/-- Local control at a single exponent. -/
structure Control (A : Set P) (W : Functional P) (L : Form P) where
  C : ℝ
  R : ℝ
  Cpos : 0 < C
  Rpos : 0 < R
  sub : closedBall L R ⊆ Residual.interior A
  bound : ∀ u ∈ closedBall L R, ‖W (packet A u)‖ ≤ C

lemma control (W : Functional P) (h : L ∈ Residual.interior A) :
    Nonempty (Control A W L) := by
  let C := ‖W (packet A L)‖ + 1
  have hC : ‖W (packet A L)‖ < C := lt_add_one _
  have hc : ContinuousAt (fun u => ‖W (packet A u)‖) L :=
    (W.continuous.continuousAt.comp (packet_cont h)).norm
  obtain ⟨R,hR,hu⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem
    ((interior_open A).mem_nhds h) (hc (gt_mem_nhds hC)))
  exact ⟨⟨C,R,(norm_nonneg _).trans_lt hC,hR,
    fun _ h' => (hu h').1,fun _ h' => le_of_lt (hu h').2⟩⟩

variable {W : Functional P}
namespace Control
variable (b : Control A W L)

def M (n : ℕ) := b.C * (Real.exp 1 / b.R)^n

lemma estimate (n : ℕ) (v : Fin n → Form P) :
    ‖times W v (packet A L)‖ ≤ (n.factorial:ℝ) * b.M n * ∏ i, ‖v i‖ := by
  by_cases hn : n = 0
  · subst n
    simpa [times,M] using! b.bound L (mem_closedBall_self b.Rpos.le)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have h := mixed_estimate W (div_pos b.Rpos hn') n
    (by rw [mul_div_cancel₀ _ hn'.ne']; exact b.sub)
    (by rw [mul_div_cancel₀ _ hn'.ne']; exact b.bound) v
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  have e : (n:ℝ)^n ≤ (Real.exp 1)^n * n.factorial := by
    apply (div_le_iff₀ (by positivity : 0 < (n.factorial:ℝ))).mp
    rw [← Real.exp_nat_mul,mul_one]
    exact Real.pow_div_factorial_le_exp _ hn'.le _
  rw [div_pow,div_div_eq_mul_div,M,div_pow]
  calc
    _ ≤ b.C * ((Real.exp 1)^n * n.factorial) / b.R^n :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left e b.Cpos.le)
        (pow_nonneg b.Rpos.le n)
    _ = _ := by ring

def series : FormalMultilinearSeries ℂ (Form P) ℂ := fun n =>
  (n.factorial:ℂ)⁻¹ • (mixed W (packet A L) n).mkContinuous
    ((n.factorial:ℝ) * b.M n) (b.estimate n)

lemma series_apply (n : ℕ) (v : Fin n → Form P) :
    b.series n v = (n.factorial:ℂ)⁻¹ • times W v (packet A L) := rfl

lemma norm_series (n : ℕ) : ‖b.series n‖ ≤ b.M n := by
  have hM : 0 ≤ b.M n := mul_nonneg b.Cpos.le
    (pow_nonneg (div_nonneg (Real.exp_pos _).le b.Rpos.le) n)
  apply ContinuousMultilinearMap.opNorm_le_bound hM
  intro v
  rw [b.series_apply,norm_smul,norm_inv,Complex.norm_natCast]
  have hn : 0 < (n.factorial:ℝ) := by positivity
  rw [inv_mul_le_iff₀ hn,← mul_assoc]
  exact b.estimate n v

def r : ℝ≥0 := ⟨b.R / Real.exp 1, (div_pos b.Rpos (Real.exp_pos _)).le⟩
lemma r_pos : 0 < b.r := div_pos b.Rpos (Real.exp_pos _)
lemma r_small : 2 * (b.r:ℝ) ≤ b.R := by
  have h : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  change 2 * (b.R / Real.exp 1) ≤ _
  rw [← mul_div_assoc,div_le_iff₀ (Real.exp_pos _),mul_comm]
  exact mul_le_mul_of_nonneg_left h b.Rpos.le

lemma radius : (b.r:ENNReal) ≤ b.series.radius := by
  apply b.series.le_radius_of_bound b.C
  intro n
  apply (mul_le_mul_of_nonneg_right (b.norm_series n) (pow_nonneg b.r.2 n)).trans
  rw [M,mul_assoc,← mul_pow]
  have he : Real.exp 1 / b.R * b.r = 1 := by
    change Real.exp 1 / b.R * (b.R / Real.exp 1) = _
    rw [div_mul_div_cancel₀ b.Rpos.ne',div_self (Real.exp_pos _).ne']
  change b.C * (Real.exp 1 / b.R * (b.r:ℝ)) ^ n ≤ b.C
  rw [he,one_pow,mul_one]

end Control

theorem diagonal (W : Functional P) {z : ℂ} (hz : z ∈ domain A L K) (n : ℕ) :
    iteratedDeriv n (fun w => W (packet A (line L K w))) z =
      times W (fun _ : Fin n => K) (packet A (line L K z)) := by
  induction n generalizing z with
  | zero => rw [iteratedDeriv_zero]; rfl
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have he : iteratedDeriv n (fun w => W (packet A (line L K w))) =ᶠ[𝓝 z]
        fun w => times W (fun _ : Fin n => K) (packet A (line L K w)) := by
      filter_upwards [(domain_open A L K).mem_nhds hz] with w hw
      exact ih hw
    rw [he.deriv_eq,line_deriv _ hz]
    rfl

end TensorWightman.QFT.Joint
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

variable [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P] {W : Functional P}

theorem Control.expansion (b : Control A W L) :
    HasFPowerSeriesOnBall (fun u => W (packet A u)) b.series L b.r := by
  refine ⟨b.radius,by exact_mod_cast b.r_pos,?_⟩
  intro K hK
  rw [Metric.eball_coe,mem_ball,dist_zero_right] at hK
  let r : ℝ≥0 := 2
  have hr : 0 < r := by norm_num [r]
  have hi : closedBall (0:ℂ) r ⊆ domain A L K := by
    intro z hz
    apply b.sub
    rw [mem_closedBall,dist_eq_norm,line,add_sub_cancel_left,_root_.norm_smul z K]
    rw [mem_closedBall,dist_zero_right] at hz
    have hz' : ‖z‖ ≤ 2 := by simpa [r] using! hz
    exact (mul_le_mul hz' hK.le (norm_nonneg _) (by norm_num)).trans b.r_small
  have h₀ := hi (mem_closedBall_self r.2)
  have h₁ : (1:ℂ) ∈ Metric.eball 0 (r:ENNReal) := by
    rw [Metric.eball_coe,mem_ball,dist_zero_right,norm_one]
    norm_num [r]
  have hd := ((line_analytic W).differentiableOn.mono hi).hasFPowerSeriesOnBall hr
  have hh := hd.hasSum_iteratedFDeriv h₁
  rw [zero_add,show line L K 1 = L + K by rw [line,_root_.one_smul ℂ K]] at hh
  convert hh using 1
  funext n
  rw [b.series_apply,← iteratedDeriv_eq_iteratedFDeriv,diagonal W h₀,
    line,_root_.zero_smul ℂ K,add_zero]

theorem analytic (W : Functional P) :
    AnalyticOnNhd ℂ (fun u => W (packet A u)) (Residual.interior A) := by
  intro L hL
  obtain ⟨b⟩ := control W hL
  exact b.expansion.analyticAt

end TensorWightman.QFT.Joint
end
end

section
open Set Filter Topology
open scoped Real
noncomputable section
namespace TensorWightman.QFT
open Profile Pairing Tube
variable {n : ℕ}

/-- A unit direction in physical three-space. -/
structure Axis where
  e : Space3
  unit : dot e e = 1

def alongX : Axis := ⟨(1,0,0),by norm_num [dot]⟩

/-- The actual physical cone is smaller than the coordinate cone used
in the analytic estimates. It is the physical cone that is invariant. -/
def causal (n : ℕ) := {p : Points n | ∀ i, future (p i)}

lemma causal_closed (n : ℕ) : IsClosed (causal n) := by
  have hf : IsClosed {q : Four | future q} := by
    have hc : Continuous (fun q : Four => mink q q) := by unfold mink dot; fun_prop
    change IsClosed ({q : Four | 0 ≤ q.1} ∩ {q : Four | 0 ≤ mink q q})
    exact (isClosed_le continuous_const continuous_fst).inter (isClosed_le continuous_const hc)
  rw [causal,ofPred_forall]
  apply isClosed_iInter
  intro i
  change IsClosed ((fun p : Points n => p i) ⁻¹' {q | future q})
  exact hf.preimage (continuous_apply i)

lemma causal_sub (n : ℕ) : causal n ⊆ Cone.cone n := by
  intro p hp i
  obtain ⟨ht,hs⟩ := hp i
  rw [mink,dot] at hs
  simp only [Prod.norm_def,max_le_iff,Real.norm_eq_abs,abs_le]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
    nlinarith [sq_nonneg (p i).2.1,sq_nonneg (p i).2.2.1,sq_nonneg (p i).2.2.2]

namespace Axis
variable (d : Axis)

/-- The spatial coefficient of the covector boost. -/
def param (a : ℝ) := (-Real.sinh a) • d.e

lemma cosh (a : ℝ) : γ (d.param a) = Real.cosh a := by
  simp only [γ,param,dot_scal,dot_scale',d.unit,mul_one,← pow_two,neg_sq,Real.sinh_sq]
  rw [show 1+(Real.cosh a ^ 2 - 1) = Real.cosh a ^ 2 by ring,
    Real.sqrt_sq (Real.cosh_pos a).le]

lemma boost_time (a : ℝ) (p : Four) : (boost (d.param a) p).1 =
    Real.cosh a * p.1 + Real.sinh a * dot d.e p.2 := by
  simp only [boost,d.cosh]
  rw [param,dot_scal]
  ring

lemma boost_space (a : ℝ) (p : Four) : (boost (d.param a) p).2 =
    p.2 + ((Real.cosh a - 1) * dot d.e p.2 + Real.sinh a * p.1) • d.e := by
  simp only [boost,d.cosh]
  rw [param,dot_scal,smul_smul]
  congr 2
  field_simp [ne_of_gt (add_pos zero_lt_one (Real.cosh_pos a))]
  linear_combination -(dot d.e p.2) * Real.cosh_sq_sub_sinh_sq a

def lift (n : ℕ) (a : ℝ) : Points n ≃L[ℝ] Points n :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun p i => B (d.param a) (p i)
    invFun := fun p i => B (-d.param a) (p i)
    left_inv := fun p => funext fun i => inverse (d.param a) (p i)
    right_inv := fun p => funext fun i => (frame (d.param a)).right (p i)
    map_add' := by intro p q; ext1 i; simp
    map_smul' := by intro r p; ext1 i; simp }

lemma lift_apply (a : ℝ) (p : Points n) (i : Fin n) :
    d.lift n a p i = boost (d.param a) (p i) := rfl

lemma lift_maps (a : ℝ) : MapsTo (d.lift n a) (causal n) (Cone.cone n) :=
  fun _ hp => causal_sub n (fun i => preserves_future (d.param a) (hp i))

def plane (y : Points n) : Points n := fun i => ((y i).1,dot d.e (y i).2 • d.e)
def turn (y : Points n) : Points n := fun i => (dot d.e (y i).2,(-(y i).1) • d.e)
def rotate (y : Points n) (θ : ℝ) : Points n :=
  y + (Real.cos θ - 1) • d.plane y + Real.sin θ • d.turn y

lemma rotate_time (y : Points n) (θ : ℝ) (i : Fin n) :
    (d.rotate y θ i).1 = Real.cos θ * (y i).1 + Real.sin θ * dot d.e (y i).2 := by
  simp only [rotate,plane,turn,Pi.add_apply,Prod.fst_add,Pi.smul_apply,Prod.smul_fst,smul_eq_mul]
  ring

lemma rotate_space (y : Points n) (θ : ℝ) (i : Fin n) :
    (d.rotate y θ i).2 = (y i).2 +
      ((Real.cos θ - 1) * dot d.e (y i).2 - Real.sin θ * (y i).1) • d.e := by
  simp only [rotate,plane,turn,Pi.add_apply,Prod.snd_add,Pi.smul_apply,Prod.smul_snd,smul_smul]
  rw [add_assoc,← add_smul,mul_neg,sub_eq_add_neg _ (Real.sin θ * _)]
/-- The imaginary parameter z = iθ rotates the time gap towards d.
The sign of the last term is tied to our lower spatial Fourier indices. -/
def orbitForm (y : Points n) (z : ℂ) : Residual.Form (Points n) :=
  Cone.exponent n y + (Complex.cosh z - 1) • Cone.exponent n (d.plane y) +
    (-Complex.I * Complex.sinh z) • Cone.exponent n (d.turn y)

lemma form_zero (y : Points n) : d.orbitForm y 0 = Cone.exponent n y := by
  ext1 p
  simp [orbitForm]

lemma form_cont (y : Points n) : Continuous (d.orbitForm y) := by
  unfold orbitForm
  exact (continuous_const.add ((Complex.continuous_cosh.sub continuous_const).smul
    continuous_const)).add ((continuous_const.mul Complex.continuous_sinh).smul continuous_const)

lemma form_diff (y p : Points n) :
    Differentiable ℂ (fun z => d.orbitForm y z p) := by
  simp only [orbitForm,add_apply,smul_apply,smul_eq_mul]
  exact ((differentiable_const _).add ((Complex.differentiable_cosh.sub (differentiable_const _)).mul
    (differentiable_const _))).add (((differentiable_const _).mul Complex.differentiable_sinh).mul
      (differentiable_const _))

lemma form_imag (y : Points n) (θ : ℝ) :
    d.orbitForm y (θ * Complex.I) = Cone.exponent n (d.rotate y θ) := by
  have h : -Complex.I * (Complex.sin θ * Complex.I) = ↑(Real.sin θ) := by
    rw [neg_mul,mul_left_comm,Complex.I_mul_I,Complex.ofReal_sin]
    ring
  ext1 p
  simp only [orbitForm,Complex.cosh_mul_I,Complex.sinh_mul_I,h,← Complex.ofReal_cos,rotate,
    map_add,map_smul,add_apply,smul_apply,smul_eq_mul,
    Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_one]

lemma lift_temporal (a : ℝ) (y p : Points n) :
    Cone.temporal y (d.lift n a p) = Cone.temporal y p +
      (Real.cosh a-1) * Cone.temporal (d.plane y) p -
      Real.sinh a * Cone.positional (d.turn y) p := by
  simp only [Cone.temporal,Cone.positional,LinearMap.coe_mk,AddHom.coe_mk,Finset.mul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [lift_apply,d.boost_time,plane,turn,dot_scal]
  ring

lemma lift_positional (a : ℝ) (y p : Points n) :
    Cone.positional y (d.lift n a p) = Cone.positional y p +
      (Real.cosh a-1) * Cone.positional (d.plane y) p +
      Real.sinh a * Cone.temporal (d.turn y) p := by
  simp only [Cone.temporal,Cone.positional,LinearMap.coe_mk,AddHom.coe_mk,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [lift_apply,d.boost_space,plane,turn,dot_add',dot_scale',dot_scal,
    dot_swap (y i).2 d.e]
  ring

lemma form_real (y : Points n) (a : ℝ) (p : Points n) :
    d.orbitForm y a p = d.orbitForm y 0 (d.lift n a p) := by
  rw [d.form_zero]
  simp only [orbitForm,add_apply,smul_apply,smul_eq_mul,
    ← Complex.ofReal_cosh,← Complex.ofReal_sinh]
  apply Complex.ext <;>
    simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
      Complex.sub_re,Complex.sub_im,Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,Complex.one_im,
      Cone.exponent_re,Cone.exponent_im,lift_temporal,lift_positional] <;> ring

end Axis
end TensorWightman.QFT
end
end

section
open Set Filter Topology
open scoped Real ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Pol
open Profile Pairing

abbrev Vec := Fin 4 → ℂ
def E0 : Vec := ![1,0,0,0]
def E (d : Axis) : Vec := ![0,↑d.e.1,↑d.e.2.1,↑d.e.2.2]
def proj (d : Axis) (u : Vec) : ℂ :=
  ↑d.e.1 * u 1 + ↑d.e.2.1 * u 2 + ↑d.e.2.2 * u 3

/-- In the (time, axis) plane set the new components to a,b. -/
def changePlane (d : Axis) (u : Vec) (a b : ℂ) : Vec :=
  u + (a - u 0) • E0 + (b - proj d u) • E d

/-- Lorentz action on upper polarization arguments dual to the lower
field indices, with the sign fixed by the point boost above. -/
def lor (d : Axis) (z : ℂ) (u : Vec) : Vec :=
  changePlane d u (Complex.cosh z * u 0 - Complex.sinh z * proj d u)
    (Complex.cosh z * proj d u - Complex.sinh z * u 0)

/-- Euclidean action on the test polarization. Coordinates are
rotated by angle -θ, so the argument is rotated by the transpose. -/
def turn (d : Axis) (θ : ℝ) (u : Vec) : Vec :=
  changePlane d u (↑(Real.cos θ) * u 0 - ↑(Real.sin θ) * proj d u)
    (↑(Real.cos θ) * proj d u + ↑(Real.sin θ) * u 0)

def wick (u : Vec) : Vec := u + ((Complex.I - 1) * u 0) • E0
def T (u : Vec) : Vec := u + (-2 * u 0) • E0
def X (d : Axis) (u : Vec) : Vec := u + (-2 * proj d u) • E d
def adj (u : Vec) : Vec := fun k => conj (u k)

variable (d : Axis) (u : Vec)

lemma proj_add (v : Vec) : proj d (u + v) = proj d u + proj d v := by
  simp [proj]; ring
lemma proj_smul (a : ℂ) : proj d (a • u) = a * proj d u := by
  simp [proj]; ring
lemma proj_zero : proj d E0 = 0 := by simp [proj,E0]
lemma proj_axis : proj d (E d) = 1 := by
  have h := congrArg (fun r : ℝ => (r:ℂ)) d.unit
  simpa [proj,E,dot] using! h

lemma time_plane (a b : ℂ) : changePlane d u a b 0 = a := by
  simp only [changePlane,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    show E d 0 = 0 from rfl,show E0 0 = 1 from rfl]
  ring
lemma proj_plane (a b : ℂ) : proj d (changePlane d u a b) = b := by
  simp only [changePlane,proj_add,proj_smul,proj_zero,proj_axis]
  ring

lemma restore : changePlane d u (u 0) (proj d u) = u := by simp [changePlane]
lemma twice (a b c e : ℂ) :
    changePlane d (changePlane d u a b) c e = changePlane d u c e := by
  simp only [changePlane,Pi.add_apply,Pi.smul_apply,smul_eq_mul,proj_add,proj_smul,
    proj_zero,proj_axis]
  funext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    show E0 0 = 1 from rfl,show E d 0 = 0 from rfl]
  ring

lemma lor_diff (k : Fin 4) : Differentiable ℂ (fun z => lor d z u k) := by
  simp only [lor,changePlane,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have hc := Complex.differentiable_cosh
  have hs := Complex.differentiable_sinh
  fun_prop

lemma wick_plane : wick u = changePlane d u (Complex.I * u 0) (proj d u) := by
  simp [wick,changePlane,sub_mul]

/-- For a lower index, complex boost followed by evaluation on a
Wick polarization equals the ordinary Euclidean rotation law. -/
lemma wick_turn (θ : ℝ) :
    lor d (θ * Complex.I) (wick u) = wick (turn d θ u) := by
  rw [wick_plane d u,wick_plane d (turn d θ u)]
  simp only [lor,turn,proj_plane,time_plane,twice,Complex.cosh_mul_I,Complex.sinh_mul_I,
    Complex.ofReal_cos,Complex.ofReal_sin]
  refine congrArg₂ (changePlane d u) ?_ ?_
  · ring
  · linear_combination -(Complex.sin θ * u 0) * Complex.I_sq

lemma T_plane : T u = changePlane d u (-(u 0)) (proj d u) := by
  simp only [T,changePlane,sub_self,zero_smul,add_zero]
  rw [show -2 * u 0 = -u 0 - u 0 by ring]
lemma X_plane : X d u = changePlane d u (u 0) (-(proj d u)) := by
  simp only [X,changePlane,sub_self,zero_smul,add_zero]
  rw [show -2 * proj d u = -proj d u - proj d u by ring]

lemma reflection_time : T (T u) = u := by
  rw [T_plane alongX (T u),T_plane alongX u,time_plane,proj_plane,twice,neg_neg,restore]
lemma reflection_axis : X d (X d u) = u := by
  rw [X_plane d (X d u),X_plane d u,time_plane,proj_plane,twice,neg_neg,restore]
lemma reflection_comm : T (X d u) = X d (T u) := by
  rw [T_plane d (X d u),X_plane d (T u),T_plane d u,X_plane d u]
  simp only [proj_plane,time_plane,twice]

lemma turn_reflect : turn d (π/2) (T u) = X d (turn d (π/2) u) := by
  rw [T_plane d u,X_plane]
  simp [turn,proj_plane,time_plane,twice]

lemma adj_wick : adj (wick u) = wick (T (adj u)) := by
  funext k
  simp only [adj,wick,T,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  fin_cases k <;> simp [E0]
  ring

lemma adj_proj : proj d (adj u) = conj (proj d u) := by simp [proj,adj]
lemma adj_X : adj (X d u) = X d (adj u) := by
  funext k
  have h : conj (E d k) = E d k := by fin_cases k <;> simp [E]
  simp only [X,adj_proj,adj,Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_add,map_mul,h]
  simp [show conj (2:ℂ) = 2 by rw [show (2:ℂ) = 1+1 by norm_num,map_add,map_one]]
lemma adj_T : adj (T u) = T (adj u) := by
  funext k
  have h : conj (E0 k) = E0 k := by fin_cases k <;> simp [E0]
  simp only [T,adj,Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_add,map_mul,h]
  simp [show conj (2:ℂ) = 2 by rw [show (2:ℂ) = 1+1 by norm_num,map_add,map_one]]
lemma adj_adj : adj (adj u) = u := by funext k; simp [adj]

/-- The input Lorentz transformation uses real rapidity only. -/
def realLor (d : Axis) (a : ℝ) (v : Vec) :=
  changePlane d v (↑(Real.cosh a) * v 0 - ↑(Real.sinh a) * proj d v)
    (↑(Real.cosh a) * proj d v - ↑(Real.sinh a) * v 0)
lemma real_lor (a : ℝ) : lor d a u = realLor d a u := by
  simp [realLor,lor]

lemma turn_add (a b : ℝ) : turn d a (turn d b u) = turn d (a + b) u := by
  simp only [turn,proj_plane,time_plane,twice,Real.cos_add,Real.sin_add,
    Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul]
  refine congrArg₂ (changePlane d u) ?_ ?_ <;> ring

lemma turn_zero : turn d 0 u = u := by simp [turn,restore]
lemma turn_adjoint (a : ℝ) : adj (turn d a u) = turn d a (adj u) := by
  funext k
  have h : conj (E d k) = E d k := by fin_cases k <;> simp [E]
  have h' : conj (E0 k) = E0 k := by fin_cases k <;> simp [E0]
  simp only [turn,changePlane,adj_proj,adj,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    map_add,map_mul,map_sub,h,h',Complex.conj_ofReal]

end TensorWightman.QFT.Pol
end
end

section
open MeasureTheory Set Filter Topology Metric
open scoped Real
noncomputable section
namespace TensorWightman.QFT
open Profile Pairing Tube
variable {n : ℕ}

/-- On an arc shorter than π the two endpoint conditions suffice. -/
lemma interpolate_pos {a b θ t : ℝ} (ha : 0 < a) (hθ : |θ| < π)
    (hb : 0 < Real.cos θ * a + Real.sin θ * b) (ht : t ∈ uIcc 0 θ) :
    0 < Real.cos t * a + Real.sin t * b := by

  have aux {r s c : ℝ} (h0 : 0 ≤ s) (hr : s ≤ r) (hr' : r < π)
      (hc : 0 < Real.cos r * a + Real.sin r * c) :
      0 < Real.cos s * a + Real.sin s * c := by
    rcases h0.eq_or_lt with h|h
    · simpa only [← h, Real.cos_zero,Real.sin_zero,one_mul,zero_mul,add_zero]
    rcases hr.eq_or_lt with he|he
    · rwa [he]
    have h1 := Real.sin_pos_of_pos_of_lt_pi h (he.trans hr')
    have h2 := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr he) (by linarith)
    have h3 := Real.sin_pos_of_pos_of_lt_pi (h.trans he) hr'
    have hm : 0 < Real.sin r * (Real.cos s * a + Real.sin s * c) := by
      have hx := add_pos (mul_pos h2 ha) (mul_pos h1 hc)
      rw [Real.sin_sub] at hx
      linarith
    exact pos_of_mul_pos_right hm h3.le
  rw [abs_lt] at hθ
  rcases le_total 0 θ with h|h
  · rw [uIcc_of_le h] at ht
    exact aux ht.1 ht.2 hθ.2 hb
  rw [uIcc_of_ge h] at ht
  have h' := aux (s := -t) (r := -θ) (c := -b) (neg_nonneg.mpr ht.2)
    (neg_le_neg ht.1) (by linarith) (by simpa using! hb)
  simpa using! h'

/-- The test function is definitionally the one used by Cone.atPoint. -/
def euclideanTest (y : Points n) := Residual.packet (Cone.cone n) (Cone.exponent n y)

abbrev Dist (n : ℕ) := RawTest n →L[ℂ] ℂ
def value (W : Dist n) (y : Points n) : ℂ := W (euclideanTest y)

namespace Axis
variable (d : Axis)

lemma positive_arc {y : Points n} {θ : ℝ} (hy : y ∈ positive n)
    (hθ : |θ| < π) (hr : d.rotate y θ ∈ positive n) {t : ℝ} (ht : t ∈ uIcc 0 θ) :
    d.rotate y t ∈ positive n := by
  intro i
  have hi := hr i
  rw [rotate_time] at hi ⊢
  exact interpolate_pos (hy i) hθ hi ht

/-- A real-rapidity distributional identity with explicit entire
coefficients yields the Wick-rotated identity. All time gaps may be
unequal and the result holds at every point in the ordered overlap. -/
theorem rotate_value {W : Dist n} (hs : Carriers.OnCompact (causal n) W)
    {y : Points n} {θ : ℝ} (hy : y ∈ positive n) (hθ : |θ| < π)
    (hr : d.rotate y θ ∈ positive n) {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hb : ∀ a : ℝ, W (pull (d.lift n a) (euclideanTest y)) = g a) :
    value W (d.rotate y θ) = g (θ * Complex.I) := by
  let arc : ℝ → ℂ := fun t => t * Complex.I
  have hc : Continuous arc := Complex.continuous_ofReal.mul continuous_const
  have hp : IsPreconnected (arc '' uIcc 0 θ) :=
    isPreconnected_uIcc.image arc hc.continuousOn
  have hz : 0 ∈ arc '' uIcc 0 θ := ⟨0,left_mem_uIcc,by simp [arc]⟩
  have hi : ∀ z ∈ arc '' uIcc 0 θ, d.orbitForm y z ∈ Residual.interior (Cone.cone n) := by
    rintro _ ⟨t,ht,rfl⟩
    dsimp only [arc]
    rw [d.form_imag]
    exact Cone.damping (d.positive_arc hy hθ hr ht)
  rw [value,euclideanTest,← d.form_imag]
  refine orbit hs (causal_closed n) (causal_sub n) (d.form_cont y)
    (d.form_diff y) (d.lift_maps) (d.form_real y) hg ?_ hp hz hi ⟨θ,right_mem_uIcc,rfl⟩
  intro a
  rw [d.form_zero]
  exact hb a

end Axis
end TensorWightman.QFT
end
end
