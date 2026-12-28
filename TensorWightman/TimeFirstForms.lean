module

public import TensorWightman.TimeFirst
public import TensorWightman.ScalarPositivity

@[expose] public section

/-!
# Scalar forms and Borchers sequences in time-first coordinates

Linearity and continuity are bundled in the two distribution types.
Sequences keep their original arity bound. Consequently the comparison
of the quadratic forms does not require truncation or rearrangement.
-/

noncomputable section
open Set Function Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.Scalar.TimeFirst
open Profile Tube Reconstruction JointVacuum

variable {n m : ℕ} {W : Family}

def pull (w : Form n) : Functional n := w.comp (transport n).symm.toContinuousLinearMap
def push (T : Functional n) : Form n := T.comp (transport n).toContinuousLinearMap

lemma pull_apply (w : Form n) (f : Test n) : pull w (transport n f) = w f :=
  congrArg w ((transport n).symm_apply_apply f)

lemma push_apply (T : Functional n) (f : Test n) : push T f = T (transport n f) := rfl

lemma pull_push (T : Functional n) : pull (push T) = T := by
  apply ContinuousLinearMap.ext
  intro F
  exact congrArg T ((transport n).apply_symm_apply F)

lemma push_pull (w : Form n) : push (pull w) = w :=
  ContinuousLinearMap.ext (pull_apply w)

def toLast (W : Family) : Scalar.Family := fun n => pull (W n)
def toFirst (D : Scalar.Family) : Family := fun n => push (D n)

theorem toLast_toFirst (D : Scalar.Family) : toLast (toFirst D) = D :=
  funext fun _ => pull_push _

theorem toFirst_toLast (W : Family) : toFirst (toLast W) = W :=
  funext fun _ => push_pull _

lemma read (W : Family) (f : Test n) : toLast W n (transport n f) = W n f :=
  pull_apply _ _

lemma back (W : Family) (F : JointTest n) : W n ((transport n).symm F) = toLast W n F := rfl

def Normalized (W : Family) : Prop := ∀ f : Test 0, W 0 f = f 0

lemma normalized_iff : Normalized W ↔ ∀ F : JointTest 0, toLast W 0 F = F 0 := by
  constructor
  · intro h F
    rw [← back,h,transport_symm_apply,map_zero]
  intro h f
  rw [← read,h,transport_apply,map_zero]

def Hermitian (W : Family) : Prop :=
  ∀ n (f g : Test n), (∀ x, g x = conj (f (x ∘ Fin.rev))) → W n g = conj (W n f)

lemma transport_star (f : Test n) :
    transport n (starTest f) = daggerTest n (transport n f) :=
  (transport n).apply_symm_apply _

lemma transport_tensor (f : Test n) (g : Test m) :
    transport (n+m) (tensorProduct f g) = JointVacuum.tensor (transport n f) (transport m g) :=
  (transport (n+m)).apply_symm_apply _

lemma transport_conj_tensor (f : Test n) (g : Test m) :
    transport (n+m) (conjTensorProduct f g) =
      JointVacuum.tensor (daggerTest n (transport n f)) (transport m g) := by
  rw [conjTensorProduct,transport_tensor,transport_star]

theorem hermitian_iff : Hermitian W ↔ Scalar.Hermitian (toLast W) := by
  constructor
  · intro h n F
    obtain ⟨f,rfl⟩ := (transport n).surjective F
    rw [← transport_star,read,read]
    exact h n f (starTest f) (star_apply f)
  intro h n f g he
  have hg : g = starTest f := SchwartzMap.ext fun x => (he x).trans (star_apply f x).symm
  rw [hg,← read,transport_star,h,read]

structure BorchersSequence where
  tests : ∀ n, Test n
  bound : ℕ
  above : ∀ n, bound < n → tests n = 0

def BorchersSequence.convert (F : BorchersSequence) : Scalar.Sequence where
  tests := fun n => transport n (F.tests n)
  bound := F.bound
  above := fun n hn => by simp only [F.above n hn,map_zero]

def sequence (F : Scalar.Sequence) : BorchersSequence where
  tests := fun n => (transport n).symm (F.tests n)
  bound := F.bound
  above := fun n hn => by simp only [F.above n hn,map_zero]

lemma convert_sequence (F : Scalar.Sequence) : (sequence F).convert = F := by
  cases F
  simp only [sequence,BorchersSequence.convert,ContinuousLinearEquiv.apply_symm_apply]

def pairing (W : Family) (F G : BorchersSequence) : ℂ :=
  ∑ n ∈ Finset.range (F.bound + 1), ∑ m ∈ Finset.range (G.bound + 1),
    W (n+m) (conjTensorProduct (F.tests n) (G.tests m))

def Positive (W : Family) : Prop :=
  ∀ F : BorchersSequence, 0 ≤ (pairing W F F).re

theorem quadratic_eq (W : Family) (F : BorchersSequence) :
    pairing W F F = Scalar.quadratic (toLast W) F.convert := by
  unfold pairing
  simp_rw [← read W,transport_conj_tensor]
  rfl

theorem positive_iff : Positive W ↔ Scalar.Positive (toLast W) := by
  constructor
  · intro h F
    have he := h (sequence F)
    rw [quadratic_eq,convert_sequence] at he
    exact he
  intro h F
  rw [quadratic_eq]
  exact h F.convert

theorem matrix_positive_iff :
    MatrixPositive (Scalar.pair (toLast W)) ↔ Positive W ∧ Hermitian W := by
  rw [Scalar.positive_iff,positive_iff,hermitian_iff]

end TensorWightman.QFT.Scalar.TimeFirst
