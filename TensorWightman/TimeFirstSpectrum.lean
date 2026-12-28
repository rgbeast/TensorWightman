module

public import TensorWightman.TimeFirstForms
public import TensorWightman.TimeFirstFourier
public import TensorWightman.ScalarDistribution

@[expose] public section

/-!
# Time-first distributional spectrum

The spectral test is evaluated by the continuous Mathlib Fourier
transform of a full Schwartz test. Its nonzero points must lie outside
the product cone. The condition includes the existence of a reduced
functional and implies common translation invariance.
-/

noncomputable section
open Set Function Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.Scalar.TimeFirst
open Profile Tube JointVacuum

variable {n : ℕ} {W : Family} {w : Form n} {u : Form (n+1)}

def Reduces (u : Form (n+1)) (w : Form n) : Prop :=
  ∀ f, u f = w (diffReduction n f)

def Outside (φ : Test n) : Prop :=
  ∀ q, φ q ≠ 0 → ∃ k, q k ∉ Future

def Supported (w : Form n) : Prop :=
  ∀ φ : Test n, Outside φ → w (fourier n φ) = 0

def SpectralCondition (W : Family) : Prop :=
  ∀ n, ∃ w : Form n, Reduces (W (n+1)) w ∧ Supported w

theorem reduces_iff : Reduces u w ↔ ByDifferences (pull u) (pull w) := by
  rw [byDifferences_iff]
  constructor
  · intro h F
    obtain ⟨f,rfl⟩ := (transport (n+1)).surjective F
    rw [pull_apply,← transport_reduce,pull_apply,h]
  intro h f
  have he := h (transport (n+1) f)
  rw [pull_apply,← transport_reduce,pull_apply] at he
  exact he

theorem outside_iff (φ : Test n) :
    Outside φ ↔ ∀ p ∈ causal n, changeVariables (waveNumber n) φ p = 0 := by
  constructor
  · intro h p hp
    by_contra hn
    obtain ⟨i,hi⟩ := h (waveNumber n p) hn
    exact hi ((waveNumber_cone p).mpr hp i)
  intro h q hq
  obtain ⟨p,rfl⟩ := (waveNumber n).surjective q
  by_contra! hn
  exact hq (h p ((waveNumber_cone p).mp hn))

theorem supported_iff : Supported w ↔ ConeSupport (pull w) := by
  rw [coneSupport_iff]
  constructor
  · intro h F hf
    obtain ⟨φ,rfl⟩ := (changeVariables (waveNumber n)).surjective F
    rw [← transport_fourier,pull_apply]
    exact h φ ((outside_iff φ).mpr hf)
  intro h φ hφ
  rw [← pull_apply w,transport_fourier]
  exact h _ ((outside_iff φ).mp hφ)

theorem spectrum_iff : SpectralCondition W ↔ ReducedSpectrum (toLast W) := by
  constructor
  · intro h n
    obtain ⟨w,hw,hs⟩ := h n
    exact ⟨pull w,reduces_iff.mp hw,coneSupport_iff.mp (supported_iff.mp hs)⟩
  intro h n
  obtain ⟨T,hT,hS⟩ := h n
  refine ⟨push T,reduces_iff.mpr ?_,supported_iff.mpr ?_⟩
  · rw [pull_push]
    exact hT
  rw [pull_push]
  exact coneSupport_iff.mpr hS

theorem SpectralCondition.unique (h : SpectralCondition W) (n : ℕ) :
    ∃! w : Form n, Reduces (W (n+1)) w ∧ Supported w := by
  obtain ⟨w,hw,hs⟩ := h n
  refine ⟨w,⟨hw,hs⟩,fun v hv => ?_⟩
  have hw' := reduced_unique (byDifferences_iff.mp (reduces_iff.mp hw))
  have hv' := reduced_unique (byDifferences_iff.mp (reduces_iff.mp hv.1))
  rw [← push_pull v,← push_pull w,← hw',← hv']

def TranslationInvariant (W : Family) : Prop :=
  ∀ n (a : Point) (f g : Test n),
    (∀ x, g x = f (fun i => x i + a)) → W n f = W n g

lemma translate_iff (a : H4) (f g : Test n) :
    (∀ x, g x = f (fun i => x i - front a)) ↔
      transport n g = translate n a (transport n f) := by
  constructor
  · intro h
    apply SchwartzMap.ext
    intro x
    rw [transport_apply,h,translate_apply,transport_apply]
    exact congrArg f (funext fun i => (map_sub front (x i) a).symm)
  intro h x
  obtain ⟨y,rfl⟩ := (chart n).surjective x
  rw [← transport_apply,h,translate_apply,transport_apply]
  exact congrArg f (funext fun i => map_sub front (y i) a)

theorem translation_iff : TranslationInvariant W ↔ Translations (toLast W) := by
  constructor
  · intro h n a F
    obtain ⟨f,rfl⟩ := (transport n).surjective F
    obtain ⟨g,hg⟩ := (transport n).surjective (translate n a (transport n f))
    rw [← hg,read,read]
    symm
    apply h n (-front a)
    simpa only [sub_eq_add_neg] using! (translate_iff a f g).mpr hg
  intro h n a f g he
  obtain ⟨b,hb⟩ := front.surjective (-a)
  have e := (translate_iff b f g).mp (by simpa only [hb,sub_neg_eq_add] using! he)
  rw [← read W f,← read W g,e,h n b]

theorem SpectralCondition.translations (h : SpectralCondition W) : TranslationInvariant W :=
  translation_iff.mpr (spectrum_iff.mp h).translations

end TensorWightman.QFT.Scalar.TimeFirst
