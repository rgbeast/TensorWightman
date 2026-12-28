module

public import TensorWightman.GramGap

@[expose] public section

/-!
# Countable matrix tests

For a countable set of species the sharp energy bound is equivalent
to a countable family of scalar tests on the local reflected Gram
matrix. Each test uses finitely many rational complex coefficients.
The energy entries themselves are limits, so this is an exact criterion
and does not certify a gap from a finite data set.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT
open Profile Tube Multi JointVacuum EuclideanStates Reconstruction
open Fields (Index)
open ComponentData (rational_sequence Kernels WightmanAxioms)

namespace Reconstruction

abbrev Probe (I : Type) := Σ s : Finset I, s → ℚ × ℚ

theorem probe_countable (I : Type) [Countable I] : Countable (Probe I) := inferInstance

def rationalComplex (z : ℚ × ℚ) : ℂ := ((z.1 : ℝ) : ℂ) + ((z.2 : ℝ) : ℂ) * Complex.I

lemma complex_sequence (z : ℂ) :
    ∃ q : ℕ → ℚ × ℚ, Tendsto (fun k => rationalComplex (q k)) atTop (𝓝 z) := by
  obtain ⟨a,ha⟩ := rational_sequence z.re
  obtain ⟨b,hb⟩ := rational_sequence z.im
  refine ⟨fun k => (a k,b k),?_⟩
  simpa only [Complex.re_add_im] using! ha.ofReal.add (hb.ofReal.mul_const Complex.I)

def Nonnegative (z : ℂ) : Prop := 0 ≤ z.re ∧ z.im = 0

lemma nonnegative_closed : IsClosed {z | Nonnegative z} :=
  (isClosed_le continuous_const Complex.continuous_re).inter
    (isClosed_eq Complex.continuous_im continuous_const)

variable {I : Type} (K : I → I → ℂ)

def finiteValue (s : Finset I) (c : s → ℂ) : ℂ :=
  ∑ i : s, ∑ j : s, conj (c i) * c j * K i j

def checkProbe (a : Probe I) := Nonnegative (finiteValue K a.1 (rationalComplex ∘ a.2))

lemma all_coefficients (h : ∀ a, checkProbe K a) (s : Finset I) (c : s → ℂ) :
    Nonnegative (finiteValue K s c) := by
  choose q hq using fun i => complex_sequence (c i)
  have ht : Tendsto (fun k i => rationalComplex (q i k)) atTop (𝓝 c) :=
    tendsto_pi_nhds.mpr hq
  have hc : Continuous (finiteValue K s) := by
    unfold finiteValue
    apply continuous_finsetSum
    intro i _
    apply continuous_finsetSum
    intro j _
    exact ((Complex.continuous_conj.comp (continuous_apply i)).mul
      (continuous_apply j)).mul continuous_const
  exact nonnegative_closed.mem_of_tendsto ((hc.tendsto c).comp ht)
    (Eventually.of_forall fun k => h ⟨s,fun i => q i k⟩)

theorem matrix_countable : MatrixPositive K ↔ ∀ a, checkProbe K a := by
  constructor
  · rintro h ⟨s,c⟩
    obtain ⟨b,hb,he⟩ := h Finset.univ (fun i : s => i.val) (rationalComplex ∘ c)
    change Nonnegative (finiteValue K s (rationalComplex ∘ c))
    rw [finiteValue,he,Nonnegative,Complex.ofReal_re,Complex.ofReal_im]
    exact ⟨hb,rfl⟩
  intro h
  apply (matrix_iff _).mpr
  intro f
  have he := all_coefficients K h f.support (fun i => f i.val)
  have hs (g : I → I → ℂ) :
      (∑ i : f.support, ∑ j : f.support, g i j) =
      ∑ i ∈ f.support, ∑ j ∈ f.support, g i j := by
    rw [Finset.sum_coe_sort _ (fun i => ∑ j : f.support, g i j)]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_coe_sort _ (g i)
  rw [finiteValue,hs (fun i j => conj (f i) * f j * K i j)] at he
  simpa only [Nonnegative,form,Finsupp.sum,Finset.mul_sum,mul_assoc] using! he

end Reconstruction

namespace EuclideanStates
variable {J : Type} {V : Windows J}

def checkEnergy (G : Sample V → Sample V → ℂ) (b : ℝ) :=
  checkProbe (fun i j => energyMatrix G i j - (b : ℂ) * centeredGram G i j)

theorem countable_bound (G : Sample V → Sample V → ℂ) (b : ℝ) :
    GramBound G b ↔ ∀ a, checkEnergy G b a := matrix_countable _

end EuclideanStates

namespace ComponentData.WightmanAxioms
variable {Tag : Type} {r : Tag → ℕ} {D : Kernels r} (h : WightmanAxioms D)
    (V : Windows (Index r))

theorem countable_tests [Countable Tag] : Countable (Probe (Sample V)) :=
  probe_countable _

theorem countable_gap_iff {M : Model (TensorLabels.Space r)} (m : Represents D M) (b : ℝ) :
    M.data.J.projection {p | p 3 ∈ Ioo 0 b} = 0 ↔
      ∀ a, checkEnergy (h.sampled V).gram b a :=
  (h.gram_gap_iff V m b).trans (countable_bound _ _)

end ComponentData.WightmanAxioms
end TensorWightman.QFT
