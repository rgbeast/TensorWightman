module

public import TensorWightman.TimeSections

/-!
# A local positive test for a continuous reflected two-point kernel

Only the behavior near one positive diagonal is used. The real part is
strictly positive. Interpreting this as a Hilbert norm also requires the
reflection-pairing identity on the same reconstructed theory.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1050000
open Set Function Filter Topology MeasureTheory Metric
open scoped Real ContDiff
open TensorWightman TensorWightman.QFT
open Profile Forward

namespace TensorWightman.QFT.ReflectionBump
open TimeSections

def positive (x : H4) : Prop := 0 < x 3

def square (f : H4 → ℝ) (K : H4 × H4 → ℂ) (p : H4 × H4) :=
  (f p.1 * f p.2) • K p

structure Reading (K : H4 × H4 → ℂ) (f : H4 → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  compact : HasCompactSupport f
  support : tsupport f ⊆ {x | positive x}
  nonneg : ∀ x, 0 ≤ f x
  unit : (∫ x, f x) = 1
  integrable : Integrable (square f K)
  strict : 0 < (∫ p, square f K p).re

lemma reading {x : H4} {K : H4 × H4 → ℂ}
    (hc : ∀ p : H4 × H4, positive p.1 → positive p.2 → ContinuousAt K p)
    (hx : positive x) (hk : 0 < (K (x,x)).re) :
    ∃ f : H4 → ℝ, Reading K f := by
  have he : ∀ᶠ p : H4 × H4 in 𝓝 (x,x),
      positive p.1 ∧ positive p.2 ∧ 0 < (K p).re := by
    have hf : Continuous (fun p : H4 × H4 => p.1 3) := by fun_prop
    have hg : Continuous (fun p : H4 × H4 => p.2 3) := by fun_prop
    exact (hf.continuousAt.eventually (lt_mem_nhds hx)).and
      ((hg.continuousAt.eventually (lt_mem_nhds hx)).and
      ((Complex.continuous_re.continuousAt.comp (hc (x,x) hx hx)).eventually (lt_mem_nhds hk)))
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp he
  let b : ContDiffBump x := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let f := b.normed volume
  have hfx : f x ≠ 0 := by
    change x ∈ support (b.normed volume)
    rw [b.support_normed_eq]
    exact mem_ball_self hr
  have eq : tsupport f = closedBall x r := b.tsupport_normed_eq
  have hp (p : H4 × H4) (hu : p ∈ tsupport f ×ˢ tsupport f) :
      positive p.1 ∧ positive p.2 ∧ 0 < (K p).re := by
    apply hs
    rw [eq] at hu
    exact mem_closedBall.mpr (max_le (mem_closedBall.mp hu.1) (mem_closedBall.mp hu.2))
  have hf : ∀ y, 0 ≤ f y := b.nonneg_normed
  have hb : HasCompactSupport f := b.hasCompactSupport_normed
  have hd : Continuous f := (show ContDiff ℝ ∞ f from b.contDiff_normed).continuous
  have hsupp : tsupport (square f K) ⊆ tsupport f ×ˢ tsupport f := by
    apply closure_minimal _ ((isClosed_tsupport _).prod (isClosed_tsupport _))
    intro p h
    change (f p.1 * f p.2) • K p ≠ 0 at h
    exact ⟨subset_tsupport _ (fun hz => h (by rw [hz,zero_mul,zero_smul])),
      subset_tsupport _ (fun hz => h (by rw [hz,mul_zero,zero_smul]))⟩
  have hcont : Continuous (square f K) := by
    apply continuous_of_tsupport
    intro p hu
    have hm := hp _ (hsupp hu)
    exact ((hd.comp continuous_fst).continuousAt.mul (hd.comp continuous_snd).continuousAt).smul
      (hc p hm.1 hm.2.1)
  have hint : Integrable (square f K) := hcont.integrable_of_hasCompactSupport
    ((hb.prod hb).of_isClosed_subset (isClosed_tsupport _) hsupp)
  refine ⟨f,b.contDiff_normed,hb,fun y hy => (hp (y,y) ⟨hy,hy⟩).1,hf,
    b.integral_normed,hint,?_⟩
  change 0 < RCLike.re (∫ p, square f K p)
  rw [← integral_re hint]
  apply integral_pos_of_integrable_nonneg_nonzero (x := (x,x)) (Complex.continuous_re.comp hcont) hint.re
  · intro p
    by_cases h : p ∈ tsupport (square f K)
    · change 0 ≤ (square f K p).re
      rw [square,Complex.smul_re,smul_eq_mul]
      exact mul_nonneg (mul_nonneg (hf _) (hf _)) (hp _ (hsupp h)).2.2.le
    change 0 ≤ (square f K p).re
    simp [image_eq_zero_of_notMem_tsupport h]
  · change (square f K (x,x)).re ≠ 0
    rw [square,Complex.smul_re,smul_eq_mul]
    exact mul_ne_zero (mul_ne_zero hfx hfx) hk.ne'

def mirror (x : H4) : H4 := WithLp.toLp 2 ![x 0,x 1,x 2,-x 3]

def pair (p : H4 × H4) : Config 2 := WithLp.toLp 2 ![mirror p.1,p.2]

def center (r : ℝ) : H4 := WithLp.toLp 2 ![0,0,0,r/2]

lemma ordered_pair {p : H4 × H4} (hx : positive p.1) (hy : positive p.2) :
    StrictMono (heights (pair p)) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i
  exact lt_trans (neg_neg_of_pos hx) hy

lemma pair_compat (r : ℝ) : pair (center r,center r) =
    WithLp.toLp 2 (fun i => WithLp.toLp 2
      (Fin.snoc (fun _ : Fin 3 => (0:ℝ))
        (Fin.append (fun _ : Fin 1 => -(r/2)) (fun _ : Fin 1 => r/2) i))) := by
  ext i k
  cases k using Fin.lastCases with
  | last =>
    change _ = Fin.snoc (α := fun _ : Fin 4 => ℝ) (fun _ : Fin 3 => (0:ℝ))
      (Fin.append (fun _ : Fin 1 => -(r/2)) (fun _ : Fin 1 => r/2) i) (Fin.last 3)
    rw [Fin.snoc_last]
    fin_cases i <;> rfl
  | cast k =>
    change _ = Fin.snoc (α := fun _ : Fin 4 => ℝ) (fun _ : Fin 3 => (0:ℝ))
      (Fin.append (fun _ : Fin 1 => -(r/2)) (fun _ : Fin 1 => r/2) i) k.castSucc
    rw [Fin.snoc_castSucc]
    fin_cases i <;> fin_cases k <;> rfl

def testPoint (p : H4 × H4) := wick (pack (pair p))

lemma testPoint_continuous : Continuous testPoint := by
  apply continuous_pi
  intro i
  simp only [testPoint,wick_apply]
  apply continuous_pi
  intro k
  fin_cases i <;> fin_cases k <;>
    simp [wickPoint,pack,pair,mirror] <;> fun_prop

lemma continuation {G : ComplexPoints 2 → ℂ} (hg : ContinuousOn G (domain (afterFirst 2)))
    {K : H4 × H4 → ℂ}
    (he : ∀ p : H4 × H4, positive p.1 → positive p.2 → K p = G (testPoint p)) :
    ∀ p : H4 × H4, positive p.1 → positive p.2 → ContinuousAt K p := by
  intro p hx hy
  have hm : testPoint p ∈ domain (afterFirst 2) :=
    wick_ordered (x := pack (pair p)) (ordered_pair hx hy)
  have hc := (hg.continuousAt ((domain_open _).mem_nhds hm)).comp
    (testPoint_continuous.continuousAt (x := p))
  apply hc.congr
  have hf : Continuous (fun p : H4 × H4 => p.1 3) := by fun_prop
  have hk : Continuous (fun p : H4 × H4 => p.2 3) := by fun_prop
  filter_upwards [hf.continuousAt.eventually (lt_mem_nhds hx),
    hk.continuousAt.eventually (lt_mem_nhds hy)] with q hq hr
  exact (he q hq hr).symm

theorem from_limit {K : H4 × H4 → ℂ} {a : ℝ → ℝ} {c : ℝ}
    (hl : Tendsto (fun r => a r • K (center r,center r)) (𝓝[>] (0:ℝ)) (𝓝 (c:ℂ)))
    (ha : ∀ r, 0 ≤ a r) (hp : 0 < c)
    (hc : ∀ p : H4 × H4, positive p.1 → positive p.2 → ContinuousAt K p) :
    ∃ f : H4 → ℝ, Reading K f := by
  have he := (Complex.continuous_re.continuousAt.tendsto.comp hl).eventually
    (lt_mem_nhds (show 0 < (c:ℂ).re from hp))
  have hg : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,hs⟩ := (hg.and he).exists
  have hz : positive (center r) := half_pos (show 0 < r from hr)
  apply reading hc hz
  change 0 < (a r • K (center r,center r)).re at hs
  rw [Complex.smul_re,smul_eq_mul] at hs
  exact pos_of_mul_pos_right hs (ha r)

end TensorWightman.QFT.ReflectionBump
