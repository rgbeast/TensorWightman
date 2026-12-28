module

public import TensorWightman.SampledPositivity

@[expose] public section

/-!
# Reflection positivity and Wightman positivity at finite order

The matrix entries use time reflection, reversal, and the Wick factors
of the individual tensor components. Only translations and spectral
support at the orders tested are needed for the converse.
-/

noncomputable section
open Set Function Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT
open Profile Tube Multi JointVacuum Reconstruction EuclideanStates
open Fields (Index)
open Lists (Cut)
open Wightman.Multiplet renaming phase → wickPhase

namespace Reconstruction

variable {I : Type} {K L : I → I → ℂ}

theorem MatrixPositive.weight (h : MatrixPositive K) (w : I → ℂ)
    (e : ∀ i j, L i j = conj (w i) * w j * K i j) : MatrixPositive L := by
  intro α s a c
  obtain ⟨b,hb,he⟩ := h s a (fun i => c i * w (a i))
  refine ⟨b,hb,Eq.trans ?_ he⟩
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [e,map_mul]
  ring

theorem positive_weight_iff (w : I → ℂ) (hw : ∀ i, w i ≠ 0)
    (e : ∀ i j, L i j = conj (w i) * w j * K i j) : MatrixPositive K ↔ MatrixPositive L := by
  refine ⟨fun h => h.weight w e,fun h => h.weight (fun i => (w i)⁻¹) ?_⟩
  intro i j
  rw [e,map_inv₀,← mul_inv,inv_mul_cancel_left₀ (mul_ne_zero (by simpa using! hw i) (hw j))]

end Reconstruction

namespace ComponentData

variable {Tag : Type} {r : Tag → ℕ} {D : Kernels r} {V : Windows (Index r)}
    {P : ℕ → Prop} {n m : ℕ}

def ReflectionPositive (D : Kernels r) (V : Windows (Index r)) (P : ℕ → Prop) : Prop :=
  MatrixPositive (fun s t : SelectedSamples V P => reflectionEntry D s.val t.val)

def phaseWeight (s : Sample V) : ℂ := ∏ k, wickPhase (s.2.1 k)

lemma phaseWeight_ne (s : Sample V) : phaseWeight s ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => Wightman.Multiplet.phase_ne _

theorem reflection_mixed (s t : Sample V)
    (hi : ShiftInvariant (D ((Cut.atLength s.1 t.1).join s.2.1 t.2.1)))
    (ht : TailSupport (D ((Cut.atLength s.1 t.1).join s.2.1 t.2.1))) :
    reflectionEntry D s t = conj (phaseWeight s) * phaseWeight t *
      mixed D (sampleTest s) (sampleTest t) := by
  rw [reflectionEntry_eq,phaseWeight,map_prod]
  let C := Cut.atLength s.1 t.1
  have he := hi.fuse ht C ((V _).inside s.2.2.property) ((V _).inside t.2.2.property)
  exact congrArg (reflectionPhase s.2.1 t.2.1 * ·) he.symm

theorem reflection_positive_iff (V : Windows (Index r)) (hs : CrossSpectrum D P)
    (hi : ∀ {n m : ℕ}, P n → P m → ∀ (i : Fin n → Index r) (j : Fin m → Index r),
      ShiftInvariant (D ((Cut.atLength n m).join i j))) :
    PositiveOn D P ↔ ReflectionPositive D V P := by
  rw [hs.positive_iff V]
  exact positive_weight_iff (fun s : SelectedSamples V P => phaseWeight s.val)
    (fun s => phaseWeight_ne s.val) fun s t => reflection_mixed _ _
      (hi s.property t.property _ _) (hs s.property t.property _ _).tails

theorem reflection_through_iff (V : Windows (Index r)) (d : ℕ)
    (hs : ∀ {n : ℕ}, n ≤ 2*d → ∀ i : Fin n → Index r, Conserved (D i))
    (hi : ∀ {n : ℕ}, n ≤ 2*d → ∀ i : Fin n → Index r, ShiftInvariant (D i)) :
    PositiveOn D (· ≤ d) ↔ ReflectionPositive D V (· ≤ d) :=
  reflection_positive_iff V (fun {_ _} hn hm _ _ => hs (by omega) _)
    (fun {_ _} hn hm _ _ => hi (by omega) _)

theorem full_reflection_iff (V : Windows (Index r))
    (hs : ∀ {n : ℕ} (i : Fin n → Index r), Conserved (D i))
    (hi : ∀ {n : ℕ} (i : Fin n → Index r), ShiftInvariant (D i)) :
    MatrixPositive (fun a b => ordered D (packetStar a) b) ↔
      MatrixPositive (fun s t : Sample V => reflectionEntry D s t) := by
  have h := reflection_positive_iff (D := D) (P := fun _ => True) V
    (fun _ _ _ _ => hs _) (fun _ _ _ _ => hi _)
  simp only [← mixed_ordered]
  constructor
  · intro hp I s a c
    have he : PositiveOn D (fun _ => True) := fun t b z => hp t (fun i => (b i).val) z
    exact h.mp he s (fun i => ⟨a i,trivial⟩) c
  intro hp I s a c
  have he : ReflectionPositive D V (fun _ => True) := fun t b z => hp t (fun i => (b i).val) z
  exact h.mpr he s (fun i => ⟨a i,trivial⟩) c

end ComponentData
end TensorWightman.QFT
