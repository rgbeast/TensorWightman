module

public import TensorWightman.ClusterTests

@[expose] public section

/-! Analytic uniqueness and positive-energy translation coefficients. -/
section
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Reeh
open Profile Last Last.Bochner
open Metric
def upper := {z : ℂ | 0 < z.im}
def closed := {z : ℂ | 0 ≤ z.im}

lemma open_upper : IsOpen upper := isOpen_lt continuous_const Complex.continuous_im
lemma closed_upper : IsClosed closed := isClosed_le continuous_const Complex.continuous_im
lemma subset : upper ⊆ closed := fun z h => show 0 ≤ z.im from le_of_lt h
lemma real_mem (x : ℝ) : (x : ℂ) ∈ closed := show (0:ℝ) ≤ 0 from le_rfl

lemma approach (x : ℝ) : (x : ℂ) ∈ closure upper := by
  let p (t : ℝ) := (x : ℂ) + t * Complex.I
  have h : Tendsto p (𝓝[>] 0) (𝓝 (x : ℂ)) := by
    simpa [p] using! ((show Continuous p by dsimp [p]; fun_prop).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  apply mem_closure_of_tendsto h
  filter_upwards [self_mem_nhdsWithin] with t ht
  simpa [upper,p] using! (show 0 < t from ht)

structure Hol (f : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ f upper
  cont : ContinuousOn f closed

def Small (f : ℂ → ℂ) :=
  ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ z ∈ closed, R ≤ ‖z‖ → ‖f z‖ ≤ ε

variable {f g : ℂ → ℂ} {C : ℝ}

lemma Hol.sub (h : Hol f) (k : Hol g) : Hol (fun z => f z - g z) :=
  ⟨h.diff.sub k.diff,h.cont.sub k.cont⟩

lemma Small.sub (h : Small f) (k : Small g) : Small (fun z => f z - g z) := by
  intro ε he
  obtain ⟨r,hr⟩ := h _ (half_pos he)
  obtain ⟨s,hs⟩ := k _ (half_pos he)
  refine ⟨max r s,fun z hz ha => (norm_sub_le _ _).trans ?_⟩
  exact (add_le_add (hr z hz (max_le_iff.mp ha).1) (hs z hz (max_le_iff.mp ha).2)).trans_eq
    (add_halves _)

lemma Hol.maximum (h : Hol f) (k : Small f) (hc : 0 < C)
    (hr : ∀ t : ℝ, ‖f t‖ ≤ C) (z : ℂ) (hz : z ∈ closed) : ‖f z‖ ≤ C := by
  have h₀ (w : ℂ) (hw : w.im = 0) : ‖f w‖ ≤ C := by
    simpa only [show (w.re : ℂ) = w from Complex.ext rfl hw.symm] using! hr w.re
  obtain ⟨R,hR⟩ := k C hc
  by_cases hi : z ∈ upper
  · let r := max R (‖z‖+1)
    let U := ball (0:ℂ) r ∩ upper
    have ho : IsOpen U := isOpen_ball.inter open_upper
    have hh : closure U ⊆ closed :=
      closure_minimal (inter_subset_right.trans subset) closed_upper
    have hm : z ∈ U := by
      refine ⟨mem_ball.mpr ?_,hi⟩
      rw [dist_zero_right]
      exact (lt_add_one _).trans_le (le_max_right _ _)
    refine Complex.norm_le_of_forall_mem_frontier_norm_le
      (isBounded_ball.subset (show U ⊆ ball (0:ℂ) r from inter_subset_left))
      ⟨h.diff.mono inter_subset_right,h.cont.mono hh⟩ ?_ (subset_closure hm)
    intro w hw
    rw [ho.frontier_eq] at hw
    have hp := hh hw.1
    by_cases ha : w ∈ upper
    · apply hR w hp
      have hb : ¬ w ∈ ball (0:ℂ) r := fun hx => hw.2 ⟨hx,ha⟩
      rw [mem_ball,dist_zero_right] at hb
      exact (le_max_left _ _).trans (not_lt.mp hb)
    exact h₀ w (le_antisymm (not_lt.mp ha) hp)
  exact h₀ z (le_antisymm (not_lt.mp hi) hz)

lemma Hol.on_boundary (h : Hol f) (h₁ : ∀ z ∈ upper, ‖f z‖ ≤ C) (x : ℝ) : ‖f x‖ ≤ C := by
  have hc : IsClosed {z ∈ closed | ‖f z‖ ≤ C} :=
    closed_upper.isClosed_le h.cont.norm continuousOn_const
  exact (closure_minimal (s := upper) (t := {z ∈ closed | ‖f z‖ ≤ C}) (fun z hz => ⟨subset hz,h₁ z hz⟩) hc (approach x)).2

end TensorWightman.QFT.Reeh
end
end

section
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Reeh
open Profile Last Last.Bochner
open Complex (I)
variable {r d : ℝ} {z : ℂ}

def kernel (d : ℝ) (z : ℂ) : ℂ := z + ↑d * I

lemma kernel_im (d : ℝ) (z : ℂ) : (kernel d z).im = z.im + d := by simp [kernel]
lemma kernel_ne (hd : 0 < d) (hz : z ∈ closed) : kernel d z ≠ 0 := by
  have hm : 0 < (kernel d z).im := by rw [kernel_im]; exact add_pos_of_nonneg_of_pos hz hd
  exact fun h => by rw [h,Complex.zero_im] at hm; exact lt_irrefl _ hm

lemma kernel_bound (hz : z ∈ closed) (d : ℝ) : d ≤ ‖kernel d z‖ := by
  refine le_trans ?_ (Complex.abs_im_le_norm _)
  rw [kernel_im]
  exact (le_add_of_nonneg_left hz).trans (le_abs_self _)

lemma norm_exp (a : ℂ) : ‖Complex.exp a‖ = Real.exp a.re := Complex.norm_exp _

def peak (r d : ℝ) (z : ℂ) := Complex.exp (I / kernel d z - ↑(d/r^2))

lemma peak_hol (r : ℝ) (hd : 0 < d) : Hol (peak r d) := by
  have hh (w : ℂ) (hw : w ∈ closed) : DifferentiableAt ℂ (peak r d) w := by
    have hn := kernel_ne hd hw
    have he : DifferentiableAt ℂ (kernel d) w :=
      differentiableAt_id.add_const _
    exact ((differentiableAt_const I).div he hn).sub_const _ |>.cexp
  exact ⟨fun w hw => (hh w (subset hw)).differentiableWithinAt,
    fun w hw => (hh w hw).continuousAt.continuousWithinAt⟩

lemma peak_bound (r : ℝ) (hd : 0 < d) (hz : z ∈ closed) :
    ‖peak r d z‖ ≤ Real.exp (1/d) := by
  rw [peak,norm_exp,Real.exp_le_exp,Complex.sub_re,Complex.ofReal_re]
  refine (sub_le_self _ (div_nonneg hd.le (sq_nonneg _))).trans ?_
  refine ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans ?_
  change ‖I / kernel d z‖ ≤ _
  rw [norm_div,Complex.norm_I]
  exact one_div_le_one_div_of_le hd (kernel_bound hz d)

lemma peak_outside (hr : 0 < r) (hd : 0 < d) (t : ℝ) (ht : r ≤ |t|) :
    ‖peak r d t‖ ≤ 1 := by
  rw [peak,norm_exp,Real.exp_le_one_iff,Complex.sub_re,Complex.ofReal_re,sub_nonpos,
    Complex.div_re,Complex.I_re,Complex.I_im,zero_mul,zero_div,zero_add,one_mul,kernel_im,
    Complex.ofReal_im,zero_add]
  apply div_le_div_of_nonneg_left hd.le (by positivity)
  have hp := pow_le_pow_left₀ hr.le ht 2
  rw [sq_abs] at hp
  simp only [Complex.normSq_apply,kernel,Complex.add_re,Complex.add_im,Complex.mul_re,
    Complex.mul_im,Complex.I_im,Complex.I_re,Complex.ofReal_im,Complex.ofReal_re]
  nlinarith [sq_nonneg d]

lemma peak_inside (r : ℝ) (hz : z ∈ upper) : ∃ d : ℝ, 0 < d ∧ 1 < ‖peak r d z‖ := by
  have hp : 0 < z.im := hz
  have hn : z ≠ 0 := fun h => by simp [h] at hp
  have hc : ContinuousAt (fun d : ℝ => ‖peak r d z‖) 0 := by
    have h : kernel 0 z ≠ 0 := by simpa [kernel] using! hn
    have he : ContinuousAt (fun d : ℝ => kernel d z) 0 :=
      continuousAt_const.add (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)
    have ht : ContinuousAt (fun d : ℝ => ((d/r^2 : ℝ) : ℂ)) 0 :=
      Complex.continuous_ofReal.continuousAt.comp (continuousAt_id.div_const _)
    exact ((continuousAt_const.div he h).sub ht).cexp.norm
  have h₀ : 1 < ‖peak r 0 z‖ := by
    simp only [peak,kernel,Complex.ofReal_zero,zero_mul,add_zero,zero_div,sub_zero,
      norm_exp,Real.one_lt_exp_iff,Complex.div_re,Complex.I_re,Complex.I_im,
      one_mul,zero_add]
    exact div_pos hp (Complex.normSq_pos.mpr hn)
  have ht : ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d := self_mem_nhdsWithin
  exact (ht.and ((hc.continuousWithinAt (s := Ioi 0)).eventually (lt_mem_nhds h₀))).exists

end TensorWightman.QFT.Reeh
end
end

section
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Reeh
open Profile Last Last.Bochner
variable {f g : ℂ → ℂ} {C r d : ℝ} {u : ℝ → ℂ}

lemma Small.weight (h : Small f) (hb : 0 < C)
    (hs : ∀ z ∈ closed, ‖g z‖ ≤ C) : Small (fun z => g z * f z) := by
  intro ε he
  obtain ⟨r,hr⟩ := h _ (div_pos he hb)
  refine ⟨r,fun z hz ha => ?_⟩
  rw [norm_mul]
  exact (mul_le_mul (hs z hz) (hr z hz ha) (norm_nonneg _) hb.le).trans_eq
    (mul_div_cancel₀ _ hb.ne')

lemma gain (h : Hol f) (k : Small f) (hr : 0 < r) (hd : 0 < d) (n : ℕ)
    (hc : 0 < C) (hb : ∀ x : ℝ, ‖f x‖ ≤ C)
    (hs : ∀ x : ℝ, |x| < r → ‖f x‖ ≤ C / Real.exp (1/d)^n) :
    ∀ z ∈ closed, ‖peak r d z‖^n * ‖f z‖ ≤ C := by
  let G := fun z => (peak r d z)^n
  have ha := peak_hol r hd
  have hg : Hol G := ⟨ha.diff.pow _,ha.cont.pow _⟩
  have hm : Hol (fun z => G z * f z) := ⟨hg.diff.mul h.diff,hg.cont.mul h.cont⟩
  have hp (z) (hz : z ∈ closed) : ‖G z‖ ≤ Real.exp (1/d)^n := by
    simp only [G,norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (peak_bound r hd hz) _
  have ht := k.weight (by positivity) hp
  have he (x : ℝ) : ‖G x * f x‖ ≤ C := by
    rw [norm_mul]
    by_cases hx : |x| < r
    · exact (mul_le_mul (hp _ (real_mem x)) (hs x hx) (norm_nonneg _) (by positivity)).trans_eq
        (mul_div_cancel₀ _ (by positivity))
    · have h₁ : ‖G x‖ ≤ 1 := by
        simp only [G,norm_pow]
        exact pow_le_one₀ (n := _) (norm_nonneg _) (peak_outside hr hd x (not_lt.mp hx))
      exact (mul_le_of_le_one_left (norm_nonneg _) h₁).trans (hb x)
  intro z hz
  simpa only [G,norm_mul,norm_pow] using! hm.maximum ht hc he z hz

def Approximable (u : ℝ → ℂ) :=
  ∀ ε : ℝ, 0 < ε → ∃ f : ℂ → ℂ, Hol f ∧ Small f ∧ ∀ x : ℝ, ‖f x - u x‖ ≤ ε

lemma interior_small (ha : Approximable u) (hc : 0 < C)
    (hb : ∀ x, ‖u x‖ ≤ C) (hr : 0 < r) (hu : ∀ x, |x| < r → u x = 0)
    {ε : ℝ} (he : 0 < ε) {z : ℂ} (hz : z ∈ upper) :
    ∃ g : ℂ → ℂ, Hol g ∧ Small g ∧ (∀ t : ℝ, ‖g t - u t‖ ≤ ε) ∧ ‖g z‖ ≤ ε := by
  obtain ⟨d,hd,hh⟩ := peak_inside r hz
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ((C+1)/ε) hh
  have h₀ : 0 < C+1 := by positivity
  obtain ⟨g,hg,hk,hf⟩ := ha (min ε (min 1 ((C+1) / Real.exp (1/d)^n))) (by positivity)
  have he' (x : ℝ) := le_min_iff.mp (hf x)
  refine ⟨g,hg,hk,fun t => (he' t).1,?_⟩
  have hb' (t : ℝ) : ‖g t‖ ≤ C+1 := by
    exact (norm_le_insert' (g t) (u t)).trans
      (add_le_add (hb t) (le_min_iff.mp (he' t).2).1)
  have hc' (t : ℝ) (ht : |t| < r) : ‖g t‖ ≤ (C+1) / Real.exp (1/d)^n := by
    simpa [hu t ht] using! (le_min_iff.mp (he' t).2).2
  exact le_of_mul_le_mul_left
    ((gain hg hk hr hd n h₀ hb' hc' z (subset hz)).trans ((div_lt_iff₀ he).mp hn).le)
    (pow_pos (lt_trans zero_lt_one hh) n)

theorem Approximable.unique (ha : Approximable u) (hc : 0 < C)
    (hb : ∀ x, ‖u x‖ ≤ C) (hr : 0 < r) (hu : ∀ x, |x| < r → u x = 0) (x : ℝ) :
    u x = 0 := by
  apply norm_le_zero_iff.mp
  by_contra! hx
  let ε := ‖u x‖/5
  have he : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨f,hf,hk,ht⟩ := ha ε he
  have hh (z : ℂ) (hz : z ∈ upper) : ‖f z‖ ≤ 3 * ε := by
    obtain ⟨g,hg,hg',ht',hp⟩ := interior_small ha hc hb hr hu he hz
    have hs (t : ℝ) : ‖f t - g t‖ ≤ 2 * ε := by
      rw [two_mul]
      refine (norm_sub_le_norm_sub_add_norm_sub _ (u t) _).trans ?_
      rw [norm_sub_rev (u t)]
      exact add_le_add (ht t) (ht' t)
    have hd := (hf.sub hg).maximum (hk.sub hg') (by positivity) hs z (subset hz)
    exact (norm_le_insert' (f z) (g z)).trans ((add_le_add hp hd).trans_eq (by ring))
  have hm := hf.on_boundary hh x
  have hd := norm_le_insert' (u x) (f x)
  rw [norm_sub_rev] at hd
  dsimp only [ε] at hm ht
  linarith [ht x]

end TensorWightman.QFT.Reeh
end
end

section
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Reeh
open Profile Last Last.Bochner
open Complex (I)

def weight (z : ℂ) := 2 * kernel 1 z

lemma weight_size {z : ℂ} (hz : z ∈ closed) : 1 ≤ ‖weight z‖ ∧ ‖z‖ ≤ ‖weight z‖ := by
  have h : 1 ≤ ‖kernel 1 z‖ := kernel_bound hz 1
  have he : z = kernel 1 z - I := by simp [kernel]
  have hs := norm_sub_le (kernel 1 z) I
  rw [← he,Complex.norm_I] at hs
  rw [weight,norm_mul,Complex.norm_ofNat]
  constructor <;> linarith

lemma weight_lower (t : ℝ) : 1+|t| ≤ ‖weight t‖ := by
  have h₁ := kernel_bound (real_mem t) 1
  have h₂ := Complex.abs_re_le_norm (kernel 1 t)
  have h₃ : (kernel 1 t).re = t := by simp [kernel]
  rw [h₃] at h₂
  change |t| ≤ ‖kernel 1 t‖ at h₂
  rw [weight,norm_mul,Complex.norm_ofNat]
  linarith

lemma weight_ne {z : ℂ} (hz : z ∈ closed) : weight z ≠ 0 :=
  norm_pos_iff.mp (zero_lt_one.trans_le (weight_size hz).1)

def reduce (N : ℕ) (f : ℂ → ℂ) (z : ℂ) := f z / weight z ^ (N+1)

variable {f : ℂ → ℂ} {C : ℝ}

lemma Hol.reduce (h : Hol f) (N : ℕ) : Hol (Reeh.reduce N f) := by
  have hd : Differentiable ℂ weight := by
    unfold weight kernel
    fun_prop
  exact ⟨h.diff.div (hd.differentiableOn.pow _) (fun _ hz =>
    pow_ne_zero _ (weight_ne (subset hz))),h.cont.div (hd.continuous.continuousOn.pow _)
      (fun _ hz => pow_ne_zero _ (weight_ne hz))⟩

lemma weight_power {z : ℂ} (hz : z ∈ closed) (N : ℕ) :
    ‖weight z‖ ≤ ‖weight z‖^(N+1) :=
  le_self_pow₀ (weight_size hz).1 (Nat.succ_ne_zero _)

lemma reduce_small (hb : ∀ z ∈ closed, ‖f z‖ ≤ C) (N : ℕ) : Small (reduce N f) := by
  intro ε he
  refine ⟨C/ε,fun z hz hr => ?_⟩
  rw [reduce,norm_div,norm_pow,div_le_iff₀ (pow_pos (norm_pos_iff.mpr (weight_ne hz)) _)]
  rw [mul_comm]
  exact (hb z hz).trans ((div_le_iff₀ he).mp
    (hr.trans ((weight_size hz).2.trans (weight_power hz N))))

def Boundary (c : ℝ → ℂ) :=
  ∃ f : ℂ → ℂ, Hol f ∧ (∃ C : ℝ, ∀ z ∈ closed, ‖f z‖ ≤ C) ∧ ∀ t : ℝ, f t = c t

lemma Boundary.add {c b : ℝ → ℂ} (hc : Boundary c) (hb : Boundary b) :
    Boundary (fun t => c t + b t) := by
  obtain ⟨f,hf,⟨C,hC⟩,he⟩ := hc
  obtain ⟨g,hg,⟨D,hD⟩,hd⟩ := hb
  exact ⟨fun z => f z + g z,⟨hf.diff.add hg.diff,hf.cont.add hg.cont⟩,
    ⟨C+D,fun z hz => (norm_add_le _ _).trans (add_le_add (hC z hz) (hD z hz))⟩,
    fun t => congrArg₂ (·+·) (he t) (hd t)⟩

lemma Boundary.mul {c : ℝ → ℂ} (hc : Boundary c) (a : ℂ) :
    Boundary (fun t => a * c t) := by
  obtain ⟨f,hf,⟨C,hC⟩,he⟩ := hc
  refine ⟨fun z => a * f z,⟨(differentiableOn_const a).mul hf.diff,continuousOn_const.mul hf.cont⟩,
    ⟨‖a‖*C,fun z hz => ?_⟩,fun t => congrArg (a*·) (he t)⟩
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hC z hz) (norm_nonneg _)

lemma boundary_zero : Boundary (fun _ => 0) :=
  ⟨fun _ => 0,⟨differentiableOn_const 0,continuousOn_const⟩,⟨0,fun _ _ => by simp⟩,fun _ => rfl⟩

end TensorWightman.QFT.Reeh
end
end

section
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Reeh
open Profile Last Last.Bochner
open Metric
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {X : Type} [NormedAddCommGroup X]

def Growth (v : X → E) :=
  ∃ N : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ x, ‖v x‖ ≤ C * (1+‖x‖)^N

def testing (v : ℝ → E) := {u : E | Boundary (fun t => ⟪u,v t⟫_ℂ)}

variable {v : ℝ → E} {N : ℕ} {C : ℝ}

def damped (v : ℝ → E) (N : ℕ) (u : E) (t : ℝ) :=
  ⟪u,v t⟫_ℂ / weight t ^ (N+1)

lemma damped_le (hb : ∀ x, ‖v x‖ ≤ C * (1+‖x‖)^N) (hc : 0 < C) (u : E) (t : ℝ) :
    ‖damped v N u t‖ ≤ ‖u‖ * C := by
  rw [damped,norm_div,norm_pow,div_le_iff₀
    (pow_pos (norm_pos_iff.mpr (weight_ne (real_mem t))) _),mul_assoc]
  refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  refine (hb t).trans (mul_le_mul_of_nonneg_left ?_ hc.le)
  apply le_trans (pow_le_pow_left₀ (by positivity) (show 1+‖t‖ ≤ ‖weight t‖ from weight_lower t) _)
  exact pow_le_pow_right₀ (weight_size (real_mem t)).1 (Nat.le_succ N)

lemma approximable (hb : ∀ x, ‖v x‖ ≤ C * (1+‖x‖)^N) (hc : 0 < C)
    (hd : Dense (testing v)) (u : E) : Approximable (damped v N u) := by
  intro ε he
  obtain ⟨w,hw,h⟩ := Metric.mem_closure_iff.mp (hd u) (ε/C) (div_pos he hc)
  obtain ⟨f,hf,⟨_,hb'⟩,ht⟩ := hw
  refine ⟨reduce N f,hf.reduce N,reduce_small hb' _,fun t => ?_⟩
  have heq : reduce N f t - damped v N u t = damped v N (w-u) t := by
    rw [reduce,damped,damped,ht,inner_sub_left,sub_div]
  rw [heq]
  rw [dist_comm,dist_eq_norm,lt_div_iff₀ hc] at h
  exact (damped_le hb hc _ _).trans h.le

theorem line_unique (hb : Growth v) (hd : Dense (testing v)) (u : E)
    (h : ∀ᶠ t : ℝ in 𝓝 0, ⟪u,v t⟫_ℂ = 0) (x : ℝ) : ⟪u,v x⟫_ℂ = 0 := by
  obtain ⟨N,C,hc,hb⟩ := hb
  obtain ⟨r,hr,hh⟩ := Metric.mem_nhds_iff.mp h
  have hu (t : ℝ) (ht : |t| < r) : damped v N u t = 0 := by
    have hm : t ∈ ball (0:ℝ) r := by rwa [mem_ball,dist_zero_right,Real.norm_eq_abs]
    rw [damped,show ⟪u,v t⟫_ℂ = 0 from hh hm,zero_div]
  have he := (approximable hb hc hd u).unique
    (C := ‖u‖*C+1) (by positivity) (fun t => (damped_le hb hc u t).trans (lt_add_one _).le)
    hr hu x
  exact (div_eq_zero_iff.mp he).resolve_right (pow_ne_zero _ (weight_ne (real_mem x)))

end TensorWightman.QFT.Reeh
end
end

section
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Reeh
open Profile Last Last.Bochner
open Reconstruction Tests Modulation Residual
open Corr (SpaceTest)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {A : H4 → SpaceTest →L[ℂ] E}

lemma one_pow (x : H4) (n : ℕ) : 1 ≤ (1+‖x‖)^n :=
  one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))

lemma local_growth (h : ∀ g, Growth (fun x => A x g)) :
    ∃ n : ℕ, ∀ᶠ g in 𝓝 (0 : SpaceTest), ∀ x,
      ‖A x g‖ ≤ (2*n+1) * (1+‖x‖)^n := by
  let : BaireSpace SpaceTest := Schwartz.baire
  let D (n : ℕ) := {g : SpaceTest | ∀ x, ‖A x g‖ ≤ n * (1+‖x‖)^n}
  have hc (n : ℕ) : IsClosed (D n) := by
    simp only [D,ofPred_forall]
    exact isClosed_iInter fun x => isClosed_le (A x).continuous.norm continuous_const
  have ha : ⋃ n, D n = univ := by
    apply eq_univ_of_forall
    intro f
    obtain ⟨N,C,_,hb⟩ := h f
    obtain ⟨k,hk⟩ := exists_nat_gt C
    refine mem_iUnion.mpr ⟨max k N,fun x => (hb x).trans ?_⟩
    exact mul_le_mul (hk.le.trans (Nat.cast_le.mpr (le_max_left _ _)))
      (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) (le_max_right _ _))
      (by positivity) (by positivity)
  obtain ⟨n,f,hf⟩ := nonempty_interior_of_iUnion_of_closed hc ha
  have ht : Tendsto (fun g : SpaceTest => g+f) (𝓝 0) (𝓝 f) := by
    simpa using! (tendsto_id (x := 𝓝 (0:SpaceTest))).add (tendsto_const_nhds (x := f))
  refine ⟨n,?_⟩
  filter_upwards [ht.eventually (mem_interior_iff_mem_nhds.mp hf)] with g hg
  intro x
  have hh : A x g = A x (g+f) - A x f := by rw [map_add,add_sub_cancel_right]
  rw [hh]
  refine (norm_sub_le _ _).trans ((add_le_add (hg x) (interior_subset hf x)).trans ?_)
  rw [add_mul,two_mul,add_mul]
  exact le_add_of_nonneg_right (by positivity)

def modulated (f : SpaceTest) (x : H4) :=
  shift (K := waves (.refl ℝ H4)) (waves_re _) f x

lemma modulated_cap (s : Orders) (f : SpaceTest) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, cap s (modulated f x) ≤ C * (1+‖x‖)^(degree s) := by
  let K := waves (.refl ℝ H4)
  let D (i : ℕ × ℕ) := (1 + ‖K‖)^i.2 * budget f i.1 i.2
  have hd (i : ℕ × ℕ) : 0 ≤ D i :=
    mul_nonneg (by positivity) (budget_nonneg _ _ _)
  have hn : 0 ≤ ∑ i ∈ s, D i := Finset.sum_nonneg (fun i _ => hd i)
  refine ⟨(∑ i ∈ s, D i)*2,by positivity,fun x => ?_⟩
  apply Seminorm.finset_sup_apply_le (by positivity)
  intro i hi
  have hk : i.1 + 1 + i.2 ≤ degree s := Finset.le_sup (f := fun i => i.1+1+i.2) hi
  apply (shift_bound (K := K) (waves_re _) f i.1 i.2 x).trans
  have hl : ‖x‖^i.2 ≤ (1+‖x‖)^(degree s) :=
    (pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) _).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) (by omega))
  rw [mul_assoc (∑ i ∈ s, D i),two_mul]
  exact mul_le_mul (Finset.single_le_sum (f := D) (fun j _ => hd j) hi)
    (add_le_add (one_pow _ _) hl) (by positivity) hn

theorem moving (h : ∀ g, Growth (fun x => A x g)) (f : SpaceTest) :
    Growth (fun x => A x (modulated f x)) := by
  obtain ⟨n,hn⟩ := local_growth h
  obtain ⟨⟨s,a⟩,ha,hs⟩ := (schwartz_withSeminorms ℂ H4 ℂ).hasBasis_zero_ball.mem_iff.mp hn
  obtain ⟨C,hc,hb⟩ := modulated_cap s f
  change 0 < a at ha
  refine ⟨degree s+n,(C+1)*(2*n+1)/a,by positivity,fun x => ?_⟩
  let g := modulated f x
  have hm := hs ((Seminorm.mem_ball_zero _).mpr
    (Tests.Pairing.scaled ha zero_lt_one g)) x
  rw [_root_.map_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg (by positivity),
    div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at hm
  have hh : cap s g + 1 ≤ (C+1) * (1+‖x‖)^degree s := by
    rw [add_mul,one_mul]
    exact add_le_add (hb x) (one_pow _ _)
  rw [div_mul_eq_mul_div,le_div_iff₀ ha,mul_comm _ a]
  exact hm.trans ((mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq
    (by rw [pow_add]; ring))

theorem moving_test (h : ∀ g, Growth (fun x => A x g)) (f : SpaceTest) :
    Growth (fun x => A x (shiftTest x f)) :=
  moving (A := fun x => (A x).comp Bochner.transform.toContinuousLinearMap)
    (fun g => h (Bochner.transform g)) (Bochner.transform.symm f)

end TensorWightman.QFT.Reeh
end
end

section
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Reeh
open Profile Last Last.Bochner
open Complex (I)
variable {z : ℂ} {t a : ℝ}

def osc (t : ℝ) (z : ℂ) := Complex.exp (z * (t * I))

lemma osc_deriv (t : ℝ) (z : ℂ) : HasDerivAt (osc t) (osc t z * (t * I)) z := by
  simpa only [one_mul,id_eq] using! ((hasDerivAt_id z).mul_const ((t:ℂ) * I)).cexp

lemma osc_norm (t : ℝ) (z : ℂ) : ‖osc t z‖ = Real.exp (-(z.im*t)) := by
  rw [osc,norm_exp]
  simp

lemma osc_le (ht : 0 ≤ t) (hz : z ∈ closed) : ‖osc t z‖ ≤ 1 := by
  rw [osc_norm,Real.exp_le_one_iff]
  exact neg_nonpos.mpr (mul_nonneg hz ht)

lemma osc_cost (ht : 0 ≤ t) (ha : 0 < a) (hz : a ≤ z.im) :
    ‖osc t z * (t * I)‖ ≤ 1/a := by
  rw [norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_of_nonneg ht,
    osc_norm,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),← mul_div_assoc,mul_one,
    le_div_iff₀ ha]
  nlinarith [Real.add_one_le_exp (z.im*t)]

variable {μ : Measure H4} {g : H4 → ℂ} {b : H4 → ℝ}
def laplace (μ : Measure H4) (g : H4 → ℂ) (b : H4 → ℝ) (z : ℂ) :=
  ∫ p, g p * osc (b p) z ∂μ

variable (hg : Integrable g μ) (hc : Continuous b) (hp : ∀ᵐ p ∂μ, 0 ≤ b p)
include hg hc in
lemma laplace_meas (z : ℂ) :
    AEStronglyMeasurable (fun p => g p * osc (b p) z) μ := by
  have h : Continuous (fun p => osc (b p) z) :=
    (continuous_const.mul ((Complex.continuous_ofReal.comp hc).mul continuous_const)).cexp
  exact hg.aestronglyMeasurable.mul h.aestronglyMeasurable

include hp in
lemma laplace_le (g : H4 → ℂ) (hz : z ∈ closed) :
    ∀ᵐ p ∂μ, ‖g p * osc (b p) z‖ ≤ ‖g p‖ := by
  filter_upwards [hp] with p h
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (osc_le h hz)

include hg hp in
lemma laplace_bound (hz : z ∈ closed) : ‖laplace μ g b z‖ ≤ ∫ p, ‖g p‖ ∂μ :=
  norm_integral_le_of_norm_le hg.norm (laplace_le hp g hz)

include hg hp hc in
theorem laplace_hol : Hol (laplace μ g b) where
  cont := by
    refine continuousOn_of_dominated (fun z _ => laplace_meas hg hc z)
      (fun _ hz => laplace_le hp g hz) hg.norm ?_
    exact ae_of_all _ (fun p => (continuous_const.mul
      (continuous_iff_continuousAt.mpr (fun z => (osc_deriv (b p) z).continuousAt))).continuousOn)
  diff := by
    intro z hz
    let a := z.im/2
    have ha : 0 < a := half_pos (show 0 < z.im from hz)
    obtain ⟨ε,hε,hs⟩ := Metric.mem_nhds_iff.mp
      (Complex.continuous_im.continuousAt.preimage_mem_nhds
        (lt_mem_nhds (show a < z.im from half_lt_self (show 0 < z.im from hz))))
    let F := fun w p => g p * osc (b p) w
    let F' := fun w p => g p * (osc (b p) w * ((b p:ℂ) * I))
    have hm : AEStronglyMeasurable (F' z) μ := by
      have he : Continuous (fun p => osc (b p) z * ((b p:ℂ) * I)) :=
        (continuous_const.mul ((Complex.continuous_ofReal.comp hc).mul continuous_const)).cexp.mul
          ((Complex.continuous_ofReal.comp hc).mul continuous_const)
      exact hg.aestronglyMeasurable.mul he.aestronglyMeasurable
    have hi : Integrable (F z) μ :=
      hg.norm.mono' (laplace_meas hg hc z) (laplace_le hp g (subset hz))
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') (Metric.ball_mem_nhds z hε)
      (Eventually.of_forall (laplace_meas hg hc)) hi hm ?_ (hg.norm.mul_const (1/a)) ?_).2.differentiableAt.differentiableWithinAt
    · filter_upwards [hp] with p h
      intro w hw
      dsimp only [F']
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (osc_cost h ha (le_of_lt (show a < w.im from hs hw)))
        (norm_nonneg _)
    · exact ae_of_all _ (fun p w _ => (osc_deriv (b p) w).const_mul (g p))

end TensorWightman.QFT.Reeh
end
end

section
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Reeh
open Profile Last Last.Bochner
open Reconstruction
open Corr (SpaceTest)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L] {W : Functionals L}
    {M : Motion E} {V : Cyclic W.kernel E}
variable {a : H4}

lemma positive_inner {p a : H4} (hp : p ∈ futureSet) (ha : a ∈ futureSet) :
    0 ≤ ⟪p,a⟫_ℝ := by
  have he : ⟪p,a⟫_ℝ = ⟪Last.spatial p,Last.spatial a⟫_ℝ + p 3 * a 3 := by
    simp [PiLp.inner_apply,Fin.sum_univ_four,Fin.sum_univ_three,Last.spatial,mul_comm]
  rw [he]
  have h := norm_inner_le_norm (𝕜 := ℝ) (Last.spatial p) (Last.spatial a)
  rw [Real.norm_eq_abs] at h
  have ht : ‖Last.spatial p‖ * ‖Last.spatial a‖ ≤ p 3 * a 3 :=
    mul_le_mul hp ha (norm_nonneg _) ((mem_future p).mp hp).1
  exact neg_le_iff_add_nonneg'.mp ((neg_le_abs _).trans (h.trans ht))

lemma coefficient {μ : Measure H4} [IsFiniteMeasure μ] {u : E}
    (h : Law M u μ) (hm : μ futureSetᶜ = 0) (ha : a ∈ futureSet) (v : E) :
    Boundary (fun t : ℝ => ⟪u,M.shift (t • a) v⟫_ℂ) := by
  let b := fun p : H4 => ⟪p,a⟫_ℝ
  have hc : Continuous b := continuous_id.inner continuous_const
  have hp : ∀ᵐ p ∂μ, 0 ≤ b p :=
    (Cluster.on_cone hm).mono (fun _ hq => positive_inner hq ha)
  have hi := h.cross_int v
  refine ⟨laplace μ (h.cross v) b,laplace_hol hi hc hp,
    ⟨_,fun z hz => laplace_bound hi hp hz⟩,fun t => ?_⟩
  dsimp only [laplace]
  rw [← h.cross_wave]
  apply integral_congr_ae
  filter_upwards with p
  dsimp only [osc,wave,b]
  rw [real_inner_smul_right,Complex.ofReal_mul,mul_assoc]

structure Spectrum (M : Motion E) (V : Cyclic W.kernel E) : Prop where
  move : ∀ x p, M.shift x (V.ket p) = V.ket (shiftWord x p)
  forward : ∀ p, SpectralZero (W.coefficient p p) futureSetᶜ

namespace Spectrum
variable (s : Spectrum M V)
include s

omit [CompleteSpace E] in
lemma paired (p q : Words L) (x : H4) :
    ⟪V.ket p,M.shift x (V.ket q)⟫_ℂ = W.coefficient p q x := by
  rw [s.move,V.gram]
  rfl

lemma analytic (p : Words L) (v : E) (ha : a ∈ futureSet) :
    Boundary (fun t : ℝ => ⟪V.ket p,M.shift (t • a) v⟫_ℂ) := by
  have hr : Regular M (V.ket p) := by
    apply regular_at_zero
    simp_rw [s.paired]
    exact (W.continuous_coefficient p p).continuousAt
  have hm := (hr.spectral_zero_iff future_closed.isOpen_compl).mp
  apply coefficient hr.bochner _ ha v
  apply hm
  simp_rw [s.paired]
  exact s.forward p

lemma projected (p l r : Words L) (x : H4) (ha : a ∈ futureSet) :
    Boundary (fun t : ℝ => ⟪V.ket p,V.ket (l ++ shiftWord (x + t • a) r)⟫_ℂ) := by
  let q := dagger W.A (dagger W.A p ++ l)
  have ht := s.analytic q (M.shift x (V.ket r)) ha
  simp_rw [← M.shift_add,add_comm _ x,s.move,V.gram,Functionals.kernel] at ht
  simpa only [q,Cluster.dagger_twice,List.append_assoc,V.gram,Functionals.kernel] using! ht

lemma dense (l r : Words L) (x : H4) (ha : a ∈ futureSet) :
    Dense (testing (fun t : ℝ => V.ket (l ++ shiftWord (x + t • a) r))) := by
  apply V.total.mono
  intro u hu
  refine TensorWightman.span_induction (p := fun u =>
    Boundary (fun t : ℝ => ⟪u,V.ket (l ++ shiftWord (x + t • a) r)⟫_ℂ)) hu ?_ ?_ ?_ ?_
  · rintro _ ⟨p,rfl⟩
    exact s.projected p l r _ ha
  · simp only [inner_zero_left]
    exact boundary_zero
  · intro u v hu hv
    simp only [inner_add_left]
    exact hu.add hv
  · intro c v hv
    simp only [inner_smul_left]
    exact hv.mul _

end Spectrum

end TensorWightman.QFT.Reeh
end
end

section
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Reeh
open Profile Last Last.Bochner
open Reconstruction
open Corr (SpaceTest)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L] {W : Functionals L}
    {M : Motion E} {V : Cyclic W.kernel E}
open Cluster

omit [CompleteSpace E] in
lemma word_growth (V : Cyclic W.kernel E) (l r : Words L) :
    Growth (fun x => V.ket (l ++ shiftWord x r)) := by
  induction r generalizing l with
  | nil =>
    refine ⟨0,‖V.ket l‖+1,by positivity,fun x => ?_⟩
    simp [shiftWord]
  | cons a r ih =>
    rcases a with ⟨i,f⟩
    let A := fun x => vectorSlot V l (shiftWord x r) i
    have h (g : SpaceTest) : Growth (fun x => A x g) := by
      change Growth (fun x => V.ket (l ++ (i,g)::shiftWord x r))
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using! ih (l ++ [(i,g)])
    exact moving_test h f

omit [CompleteSpace E] [InnerProductSpace ℂ E] in
lemma Growth.line {v : H4 → E} (hv : Growth v) (x a : H4) :
    Growth (fun t : ℝ => v (x + t • a)) := by
  obtain ⟨N,C,hc,hb⟩ := hv
  refine ⟨N,C*(1+‖x‖+‖a‖)^N,by positivity,fun t => (hb _).trans ?_⟩
  rw [mul_assoc,← mul_pow]
  apply mul_le_mul_of_nonneg_left _ hc.le
  apply pow_le_pow_left₀ (by positivity)
  have hh := norm_add_le x (t • a)
  rw [norm_smul] at hh
  nlinarith [norm_nonneg x,norm_nonneg t,norm_nonneg a]

lemma cones_span (x : H4) : ∃ b ∈ futureSet, x+b ∈ futureSet := by
  let t := ‖Last.spatial x‖ + |x 3|
  let b : H4 := WithLp.toLp 2 ![0,0,0,t]
  have h₀ : spaceMap b = 0 := by
    ext i
    fin_cases i <;> rfl
  refine ⟨b,?_,?_⟩
  · change ‖spaceMap b‖ ≤ t
    rw [h₀,norm_zero]
    dsimp only [t]
    positivity
  · change ‖spaceMap (x+b)‖ ≤ x 3 + t
    rw [map_add,h₀,add_zero]
    change ‖Last.spatial x‖ ≤ x 3 + (‖Last.spatial x‖ + |x 3|)
    linarith [neg_le_abs (x 3)]

def Propagates (f : H4 → ℂ) := ∀ x a, a ∈ futureSet →
  (∀ᶠ t : ℝ in 𝓝 0, f (x + t • a) = 0) → ∀ t : ℝ, f (x + t • a) = 0

lemma Propagates.from_neighborhood {f : H4 → ℂ} (h : Propagates f)
    {x : H4} (hv : ∀ᶠ y in 𝓝 x, f y = 0) (a : H4) (ha : a ∈ futureSet) (t : ℝ) :
    f (x + t • a) = 0 := by
  have hh : Tendsto (fun s : ℝ => x + s • a) (𝓝 0) (𝓝 x) := by
    simpa using! ((continuous_const (y := x)).add
      (continuous_id.smul (continuous_const (y := a)))).tendsto (0:ℝ)
  exact h x a ha (hh.eventually hv) t

theorem Propagates.everywhere {f : H4 → ℂ} (h : Propagates f)
    {x : H4} (hv : ∀ᶠ y in 𝓝 x, f y = 0) (z : H4) : f z = 0 := by
  obtain ⟨b,hb,ha⟩ := cones_span (z-x)
  let a := z-x+b
  have hh : Tendsto (fun s : ℝ => x + s • b) (𝓝 0) (𝓝 x) := by
    simpa using! ((continuous_const (y := x)).add
      (continuous_id.smul (continuous_const (y := b)))).tendsto (0:ℝ)
  have ht : ∀ᶠ t : ℝ in 𝓝 0, f (x+a+t • b) = 0 := by
    filter_upwards [hh.eventually hv.eventually_nhds] with t h₁
    rw [add_right_comm]
    simpa only [one_smul] using! h.from_neighborhood h₁ a ha 1
  have he := h (x+a) b hb ht (-1)
  rwa [neg_one_smul,show x + a + -b = z by dsimp only [a]; abel] at he

theorem Spectrum.propagates (s : Spectrum M V) (u : E) (l r : Words L) :
    Propagates (fun x => ⟪u,V.ket (l ++ shiftWord x r)⟫_ℂ) :=
  fun x a ha => line_unique ((word_growth V l r).line x a) (s.dense l r x ha) u

theorem Spectrum.unique (s : Spectrum M V) (u : E) (l r : Words L)
    {x : H4} (h : ∀ᶠ y in 𝓝 x, ⟪u,V.ket (l ++ shiftWord y r)⟫_ℂ = 0) (z : H4) :
    ⟪u,V.ket (l ++ shiftWord z r)⟫_ℂ = 0 :=
  (s.propagates u l r).everywhere h z

end TensorWightman.QFT.Reeh
end
end

section
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Reeh
open Profile Last Last.Bochner
open Reconstruction Cluster
open Corr (SpaceTest)
open ChargeBoundary
variable {L : Type} {U : Set H4} {f : SpaceTest} {x y : H4} {N : ℕ}
open Metric

def Inside (U : Set H4) (f : SpaceTest) :=
  HasCompactSupport ⇑f ∧ tsupport f ⊆ U

def Localized (U : Set H4) (p : Words L) := ∀ a ∈ p, Inside U a.2

lemma localized_cons {a : L × SpaceTest} {p : Words L} :
    Localized U (a::p) ↔ Inside U a.2 ∧ Localized U p := by
  simp [Localized]

lemma shift_zero (f : SpaceTest) : shiftTest 0 f = f := by
  apply SchwartzMap.ext
  intro p
  rw [shift_value,sub_zero]

lemma shift_add (x y : H4) (f : SpaceTest) :
    shiftTest (x+y) f = shiftTest x (shiftTest y f) := by
  apply SchwartzMap.ext
  intro p
  rw [shift_value,shift_value,shift_value,sub_add_eq_sub_sub]

lemma word_zero (p : Words L) : shiftWord 0 p = p := by simp [shiftWord,shift_zero]

lemma word_add (x y : H4) (p : Words L) :
    shiftWord (x+y) p = shiftWord x (shiftWord y p) := by
  simp only [shiftWord,List.map_map,comp_def,shift_add]

lemma shift_inside (hu : IsOpen U) (hf : Inside U f) :
    ∀ᶠ x : H4 in 𝓝 0, Inside U (shiftTest x f) := by
  obtain ⟨r,hr,h⟩ := hf.1.exists_thickening_subset_open hu hf.2
  filter_upwards [ball_mem_nhds (0:H4) hr] with x hx
  refine ⟨shift_compact _ hf.1,fun y hy => h (mem_thickening_iff.mpr
    ⟨y-x,shift_support _ _ hy,?_⟩)⟩
  rw [dist_eq_norm,sub_sub_cancel]
  rwa [mem_ball,dist_zero_right] at hx

lemma local_shifts (hu : IsOpen U) {p : Words L} (hp : Localized U p) :
    ∀ᶠ x : H4 in 𝓝 0, Localized U (shiftWord x p) := by
  induction p with
  | nil => simp [shiftWord,Localized]
  | cons a p ih =>
    obtain ⟨h₁,h₂⟩ := localized_cons.mp hp
    filter_upwards [shift_inside hu h₁,ih h₂] with x hx hy
    exact localized_cons.mpr ⟨hx,hy⟩

theorem shifted_samples (hu : IsOpen U) (hne : U.Nonempty)
    (D : SpaceTest →L[ℂ] ℂ) (hd : ∀ g, Inside U g → ∀ x, D (shiftTest x g) = 0)
    (f : SpaceTest) : D f = 0 := by
  obtain ⟨y,hy⟩ := hne
  obtain ⟨N,hN⟩ := eventually_atTop.1 (center_small
    ((continuous_id.add (continuous_const (y := y))).continuousAt.preimage_mem_nhds
      (hu.mem_nhds (show (0:H4)+y ∈ U by simpa using! hy))))
  apply samples_determine N D _ f
  rintro _ ⟨⟨i,k⟩,rfl⟩
  let x := TopologicalSpace.denseSeq H4 i
  have hg : Inside U (shiftTest y (center (N+k))) := by
    refine ⟨shift_compact _ (center_compact _),fun z hz => ?_⟩
    have he : z-y+y ∈ U := hN _ (Nat.le_add_right N k) (shift_support _ _ hz)
    rwa [sub_add_cancel] at he
  have he := hd _ hg (x-y)
  rw [← shift_add,sub_add_cancel] at he
  exact he

end TensorWightman.QFT.Reeh
end
end
