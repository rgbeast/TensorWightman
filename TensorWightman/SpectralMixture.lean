module

public import TensorWightman.SpectralTests

/-!
# Exact support of a compact mixture of diagonal translation coefficients

A family may use different Hilbert spaces. The only common objects are
complex translation coefficients. Pointwise continuity in the compact
parameter and full support of its measure promote vanishing of a mixture
on an open momentum set to vanishing in every phase, including null phases.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology MeasureTheory
open scoped Real InnerProductSpace ComplexConjugate ENNReal
open TensorWightman TensorWightman.QFT
open Profile Last Last.Bochner

namespace TensorWightman.QFT.SpectralMixture

def test (f : Test) (c : H4 → ℂ) := ∫ x, transform f x * c (scale x)

def NonnegativeTests (c : H4 → ℂ) (S : Set H4) :=
  ∀ a : D, (∀ p, 0 ≤ a p) → tsupport (D.complex a) ⊆ S →
    (test (D.complex a) c).re = 0

structure Diagonal (c : H4 → ℂ) : Prop where
  continuous : Continuous c
  bound : ∀ x, ‖c x‖ ≤ ‖c 0‖
  positive : ∀ a : D, (∀ p, 0 ≤ a p) → 0 ≤ (test (D.complex a) c).re
  detects : ∀ S, IsOpen S → NonnegativeTests c S → SpectralZero c S

section Origin
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : Motion E} {v : E}

theorem diagonal (h : Regular M v) :
    Diagonal (fun x => ⟪v,M.shift x v⟫_ℂ) where
  continuous := continuous_const.inner h
  bound x := by
    rw [M.shift_zero,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg _),sq]
    exact (norm_inner_le_norm _ _).trans (by rw [Motion.shift,M.unitary])
  positive := h.positive
  detects S hs hz := by
    apply h.spectral_zero
    rw [Regular.lawMeasure,h.positive.on_open hs]
    apply le_antisymm _ bot_le
    refine iSup₂_le fun K hk => ?_
    obtain ⟨a,ha,ht⟩ := compact_in_open K.isCompact hs hk
    have hh : h.L a = 0 := hz a ha.1 ht
    apply (ENNReal.ofReal_le_ofReal (h.positive.cost_le (K := K) ha)).trans
    simp [hh]

end Origin

variable {I : Type} [MetricSpace I] [CompactSpace I]
    {c : I → H4 → ℂ} {S : Set H4}

structure Family (c : I → H4 → ℂ) : Prop where
  law : ∀ i, Diagonal (c i)
  param : ∀ x, Continuous fun i => c i x

namespace Family
variable (h : Family c)
include h

theorem bound : ∃ L : ℝ, ∀ i x, ‖c i x‖ ≤ L := by
  obtain ⟨L,hL⟩ := isCompact_univ.bddAbove_image (h.param 0).norm.continuousOn
  exact ⟨L,fun i x => ((h.law i).bound x).trans (hL ⟨i,mem_univ _,rfl⟩)⟩

theorem continuous (f : Test) : Continuous (fun i => test f (c i)) := by
  obtain ⟨L,hL⟩ := h.bound
  exact continuous_of_dominated (F := fun i x => transform f x * c i (scale x))
    (fun i => ((transform f).continuous.mul ((h.law i).continuous.comp
      scale_continuous)).aestronglyMeasurable)
    (fun i => ae_of_all _ (fun x => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hL i _) (norm_nonneg _)))
    ((transform f).integrable.norm.mul_const L)
    (ae_of_all _ fun x => continuous_const.mul (h.param _))

theorem closed (S : Set H4) : IsClosed {i | SpectralZero (c i) S} := by
  simp only [SpectralZero,ofPred_forall]
  exact isClosed_iInter fun f => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_eq (h.continuous f) continuous_const

theorem all_of_dense {U : Set I} (hd : Dense U)
    (hz : ∀ i ∈ U, SpectralZero (c i) S) : ∀ i, SpectralZero (c i) S :=
  fun i => (closure_minimal (fun j hj => hz j hj) (h.closed S)) (hd i)

variable [MeasurableSpace I] [BorelSpace I] (μ : Measure I) [IsFiniteMeasure μ]

omit h in
def mean (μ : Measure I) (c : I → H4 → ℂ) (x : H4) := ∫ i, c i x ∂μ

theorem integral_test (f : Test) :
    (∫ i, test f (c i) ∂μ) = test f (mean μ c) := by
  let G := fun i x => transform f x * c i (scale x)
  have hm : Measurable (uncurry G) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun x => continuous_const.mul (h.param _))
      (fun i => ((transform f).continuous.mul ((h.law i).continuous.comp
        scale_continuous)).measurable)
  obtain ⟨L,hL⟩ := h.bound
  have hi : Integrable (uncurry G) (μ.prod volume) := by
    apply ((integrable_const L).mul_prod (transform f).integrable.norm).mono'
      hm.aestronglyMeasurable
    filter_upwards with p
    change ‖transform f p.2 * c p.1 (scale p.2)‖ ≤ L * ‖transform f p.2‖
    rw [norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (hL _ _) (norm_nonneg _)
  refine (integral_integral_swap hi).trans ?_
  exact integral_congr_ae (ae_of_all _ fun _ => integral_const_mul _ _)

variable [μ.IsOpenPosMeasure]

theorem zero_iff (hs : IsOpen S) :
    SpectralZero (mean μ c) S ↔ ∀ i, SpectralZero (c i) S := by
  constructor
  · intro hz i
    apply (h.law i).detects S hs
    intro a ha ht
    let f := D.complex a
    let F := fun i => test f (c i)
    have he : (∫ i, F i ∂μ) = 0 := (h.integral_test μ f).trans (hz f (complex_support a) ht)
    have hi : Integrable F μ := (h.continuous f).integrable_of_hasCompactSupport
      (isClosed_closure.isCompact)
    have h0 : (∫ i, (F i).re ∂μ) = 0 :=
      (integral_re hi).trans (by rw [he];rfl)
    have hp : 0 ≤ (fun i => (F i).re) := fun i => (h.law i).positive a ha
    have hn := (integral_eq_zero_iff_of_nonneg hp hi.re).mp h0
    exact congrFun (Measure.eq_of_ae_eq hn (Complex.continuous_re.comp (h.continuous f)) continuous_const) i
  · intro hz f hf ht
    change test f (mean μ c) = 0
    rw [← h.integral_test μ]
    exact integral_eq_zero_of_ae (ae_of_all _ fun i => hz i f hf ht)

theorem zero_iff_ae (hs : IsOpen S) :
    SpectralZero (mean μ c) S ↔ ∀ᵐ i ∂μ, SpectralZero (c i) S := by
  rw [h.zero_iff μ hs]
  exact ⟨fun hz => ae_of_all _ hz,fun hz => h.all_of_dense (μ.dense_of_ae hz) (fun _ hi => hi)⟩

end Family

end TensorWightman.QFT.SpectralMixture
