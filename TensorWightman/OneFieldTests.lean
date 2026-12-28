module

public import TensorWightman.ReflectedState
public import TensorWightman.OneFieldSpectrum

/-!
# Comparing Euclidean and Minkowski spectral tests of one label

An arbitrary bounded operator annihilates the Euclidean smearings
in any one positive-time window exactly when it annihilates the full
one-field Minkowski subspace. This includes every Borel projection.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open Set Function Filter Topology MeasureTheory Metric
open scoped Real ContDiff InnerProductSpace ComplexConjugate
open TensorWightman TensorWightman.QFT TensorWightman.QFT.Wightman
open Profile Tube JointVacuum Reconstruction

namespace TensorWightman.QFT.OneFieldTests
open ReflectedState EuclideanStates
open _root_.TensorWightman.QFT.Multi (delta)
variable {L : Type} [AddCommGroup L] [Module ℂ L] (M : Model L)

def unpack (z : Points 1) : H4 :=
  WithLp.toLp 2 ![(z 0).2.1,(z 0).2.2.1,(z 0).2.2.2,(z 0).1]

lemma site_unpack (z : Points 1) : site (unpack z) = z := by
  funext i
  fin_cases i
  rfl

def window (V : Set H4) (ho : IsOpen V) (hn : V.Nonempty)
    (hp : ∀ x ∈ V, ReflectionBump.positive x) : Window 1 where
  region := unpack ⁻¹' V
  isOpen := ho.preimage (by
    unfold unpack
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp (f := fun z : Points 1 =>
      ![(z 0).2.1,(z 0).2.2.1,(z 0).2.2.2,(z 0).1]) ?_
    apply continuous_pi
    intro k
    fin_cases k <;> simp <;> fun_prop)
  inside := by
    intro z hz
    exact site_unpack z ▸ inside (hp _ hz)
  nonempty := by
    obtain ⟨x,hx⟩ := hn
    have he : unpack (site x) = x := by ext i; fin_cases i <;> rfl
    exact ⟨site x,show unpack (site x) ∈ V from he.symm ▸ hx⟩

abbrev realKet (u : L) (g : Corr.SpaceTest) : M.Space := M.ket [(u,g)]

lemma from_real (u : L) (P : M.Space →L[ℂ] M.Space)
    (h : ∀ g, P (realKet M u g) = 0) (x : H4) : P (ket M u x) = 0 := by
  have he : P.comp (M.state (label u)) = 0 := by
    apply product_ext
    intro f
    rw [ContinuousLinearMap.comp_apply,M.state_product]
    exact h (f 0)
  have hf := DFunLike.congr_fun he (ComponentData.laplaceTest (delta 1 (site x)))
  change P (M.fields.system.positions (label u)
    (toMomentum 1 (toPosition 1 (System.positionTest (delta 1 (site x)))))) = 0 at hf
  rw [momentum_position] at hf
  exact hf

lemma point_iff (hw : M.fields.system.Fixed) (u : L) (P : M.Space →L[ℂ] M.Space)
    {V : Set H4} (ho : IsOpen V) (hn : V.Nonempty)
    (hp : ∀ x ∈ V, ReflectionBump.positive x) :
    (∀ x ∈ V, P (ket M u x) = 0) ↔ (∀ g, P (realKet M u g) = 0) := by
  constructor
  · intro h g
    let v := P (realKet M u g)
    have hz := System.annihilate_rational hw (label u) (window V ho hn hp)
      (ContinuousLinearMap.adjoint P v) (by
        intro q hq
        rw [ContinuousLinearMap.adjoint_inner_left]
        let z := ComponentData.embed q
        have he := h (unpack z) hq
        unfold ket at he
        rw [site_unpack] at he
        rw [he,inner_zero_right])
    let F := toMomentum 1 (product (fun _ => g))
    have he := DFunLike.congr_fun hz (System.flip 1 (Lists.push 1 F))
    change ⟪ContinuousLinearMap.adjoint P v,M.fields.system.positions (label u)
      (Lists.pull 1 (System.flip 1 (System.flip 1 (Lists.push 1 F))))⟫_ℂ = 0 at he
    rw [System.flip_flip,Lists.pull_push,ContinuousLinearMap.adjoint_inner_left] at he
    change ⟪v,P (M.state (label u) (product (fun _ => g)))⟫_ℂ = 0 at he
    rw [M.state_product] at he
    exact (inner_self_eq_zero (𝕜 := ℂ)).mp (show ⟪v,v⟫_ℂ = 0 from he)
  intro h x _
  exact from_real M u P h x

structure Bump (V : Set H4) (f : H4 → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  compact : HasCompactSupport f
  support : tsupport f ⊆ V
  nonneg : ∀ x, 0 ≤ f x
  unit : (∫ x, f x) = 1

variable {V : Set H4} {f : H4 → ℝ}

lemma integrable (u : L) (hp : ∀ x ∈ V, ReflectionBump.positive x)
    (h : Bump V f) : Integrable (weighted M u f) := by
  have hf := h.smooth.continuous
  have hs : tsupport (weighted M u f) ⊆ tsupport f := by
    apply closure_minimal _ (isClosed_tsupport f)
    intro x hx
    exact subset_tsupport _ (fun hz => hx (by simp [weighted,hz]))
  have hc : Continuous (weighted M u f) := by
    apply continuous_of_tsupport
    intro x hx
    exact ((Complex.continuous_ofReal.comp hf).continuousAt).smul
      (ket_cont M u (hp x (h.support (hs hx))))
  exact hc.integrable_of_hasCompactSupport (h.compact.of_isClosed_subset (isClosed_tsupport _) hs)

lemma separate (u : L) (P : M.Space →L[ℂ] M.Space)
    (ho : IsOpen V) (hp : ∀ x ∈ V, ReflectionBump.positive x)
    (h : ∀ g, Bump V g → P (vector M u g) = 0) (x : H4) (hx : x ∈ V) :
    P (ket M u x) = 0 := by
  by_contra hn
  let a := P (ket M u x)
  have ha : 0 < ‖a‖ := norm_pos_iff.mpr hn
  have hc := P.continuous.continuousAt.comp (ket_cont M u (hp x hx))
  have he : ∀ᶠ y in 𝓝 x, y ∈ V ∧ dist (P (ket M u y)) a < ‖a‖/2 :=
    (ho.eventually_mem hx).and (hc.eventually (ball_mem_nhds a (half_pos ha)))
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp he
  let b : ContDiffBump x := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let g := b.normed (volume : Measure H4)
  have hb : Bump V g := ⟨b.contDiff_normed,b.hasCompactSupport_normed,
    fun y hy => (hs (show y ∈ closedBall x r from b.tsupport_normed_eq.subset hy)).1,
    b.nonneg_normed,b.integral_normed⟩
  have hi : Integrable g := hb.smooth.continuous.integrable_of_hasCompactSupport hb.compact
  have hj := integrable M u hp hb
  have hu : ‖∫ y, P (weighted M u g y) - g y • a‖ ≤ ∫ y, g y * (‖a‖/2) := by
    apply norm_integral_le_of_norm_le (hi.mul_const _)
    filter_upwards with y
    rw [weighted,map_smul,Complex.coe_smul,← smul_sub,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (hb.nonneg y)]
    by_cases hy : g y = 0
    · simp [hy]
    have hm : y ∈ closedBall x r := b.tsupport_normed_eq.subset (subset_tsupport _ hy)
    exact mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact (hs hm).2.le) (hb.nonneg _)
  rw [integral_sub (P.integrable_comp hj) (hi.smul_const a),P.integral_comp_comm hj,
    integral_smul_const,integral_mul_const,hb.unit,one_mul,one_smul] at hu
  have hz : P (∫ y, weighted M u g y) = 0 := h g hb
  rw [hz,zero_sub,norm_neg] at hu
  exact (half_lt_self ha).not_ge hu

def euclidean (u : L) (g : Corr.SpaceTest) : M.Space := ∫ x, g x • ket M u x

theorem complex_of_zero (u : L) (P : M.Space →L[ℂ] M.Space)
    (h : ∀ g, P (realKet M u g) = 0) (g : Corr.SpaceTest) (hg : HasCompactSupport ⇑g)
    (hs : ∀ x ∈ tsupport g, ReflectionBump.positive x) :
    P (euclidean M u g) = 0 := by
  have hq := from_real M u P h
  have hb : tsupport (fun x => g x • ket M u x) ⊆ tsupport g := by
    apply closure_minimal _ (isClosed_tsupport g)
    intro x hx
    exact subset_tsupport _ (fun he => hx (by simp [he]))
  have hc : Continuous (fun x => g x • ket M u x) := by
    apply continuous_of_tsupport
    intro x hx
    exact g.continuous.continuousAt.smul (ket_cont M u (hs x (hb hx)))
  have hi := hc.integrable_of_hasCompactSupport (μ := volume)
    (hg.of_isClosed_subset (isClosed_tsupport _) hb)
  rw [euclidean,← P.integral_comp_comm hi]
  simp only [map_smul,hq,smul_zero,integral_zero]

lemma restrict (u : L) (P : M.Space →L[ℂ] M.Space) (hp : ∀ x ∈ V, ReflectionBump.positive x)
    (h : ∀ g : Corr.SpaceTest, HasCompactSupport ⇑g →
      (∀ x ∈ tsupport g, ReflectionBump.positive x) → P (euclidean M u g) = 0)
    (g : H4 → ℝ) (hg : Bump V g) : P (vector M u g) = 0 := by
  let k := testOfCompact (Complex.ofReal ∘ g) (Complex.ofRealCLM.contDiff.comp hg.smooth)
    (hg.compact.comp_left Complex.ofReal_zero)
  have hk : HasCompactSupport ⇑k := hg.compact.comp_left Complex.ofReal_zero
  have hs : tsupport k ⊆ tsupport g := by
    apply closure_minimal _ (isClosed_tsupport g)
    intro x hx
    change (g x : ℂ) ≠ 0 at hx
    exact subset_tsupport _ (fun he => hx (by simp [he]))
  exact h k hk (fun _ hy => hp _ (hg.support (hs hy)))

theorem test_iff (hw : M.fields.system.Fixed) (u : L) (P : M.Space →L[ℂ] M.Space)
    (ho : IsOpen V) (hn : V.Nonempty) (hp : ∀ x ∈ V, ReflectionBump.positive x) :
    (∀ g, Bump V g → P (vector M u g) = 0) ↔ (∀ g, P (realKet M u g) = 0) := by
  refine ⟨fun h => (point_iff M hw u P ho hn hp).mp (separate M u P ho hp h),?_⟩
  intro h g hg
  exact restrict M u P hp (complex_of_zero M u P h) g hg

theorem all_iff (hw : M.fields.system.Fixed) (u : L) (P : M.Space →L[ℂ] M.Space)
    (ho : IsOpen V) (hn : V.Nonempty) (hp : ∀ x ∈ V, ReflectionBump.positive x) :
    (∀ g, Bump V g → P (vector M u g) = 0) ↔
    (∀ g : Corr.SpaceTest, HasCompactSupport ⇑g →
      (∀ x ∈ tsupport g, ReflectionBump.positive x) → P (euclidean M u g) = 0) := by
  refine ⟨fun h => complex_of_zero M u P ((test_iff M hw u P ho hn hp).mp h),?_⟩
  intro h g hg
  exact restrict M u P hp h g hg

/-- Either side may be used at every fixed Borel set. The right hand
side is a single *Minkowski* wave test, not a Euclidean point sample. -/
theorem wave_iff (hw : M.fields.system.Fixed) (u : L)
    {A : Corr.SpaceTest →L[ℂ] M.Space} (ha : OneFieldSpectrum.Translates M.data A)
    (he : ∀ g, A g = realKet M u g)
    {U S : Set H4} {k : Corr.SpaceTest} (hk : Reeh.WaveTest U k) (hs : MeasurableSet S) :
    (∀ g : Corr.SpaceTest, HasCompactSupport ⇑g →
      (∀ x ∈ tsupport g, ReflectionBump.positive x) →
        M.data.J.projection S (euclidean M u g) = 0) ↔
      M.data.J.projection S (A k) = 0 := by
  let V := {x : H4 | ReflectionBump.positive x}
  have ho : IsOpen V := isOpen_lt continuous_const (by fun_prop : Continuous (fun x : H4 => x 3))
  have hn : V.Nonempty := ⟨ReflectionBump.center 1,half_pos (zero_lt_one : (0:ℝ) < 1)⟩
  rw [← all_iff M hw u _ ho hn (fun _ h => h),test_iff M hw u _ ho hn (fun _ h => h),
    ha.null_iff hk hs]
  exact forall_congr' fun g => by rw [he g]

end TensorWightman.QFT.OneFieldTests
