module

public import TensorWightman.PacketConstraints
public import TensorWightman.CountableAxioms

@[expose] public section

/-!
# Finite tests for the kinematic laws

Each law below is a scalar polynomial test on finitely many packets.
The symmetry and spectral tests use dense sets within their support
conditions. Positivity uses rational complex coefficients.
-/

noncomputable section
open Function Filter Set Topology Sum
open scoped Real ComplexConjugate Classical

namespace TensorWightman.QFT.ComponentData.FiniteTests
open Profile Tube Reconstruction JointVacuum Constraints Testing
open Fields (Index)

variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}

def pair (a b : TestPacket r) : Term r :=
  .atom (concatenate (packetStar a) b)

lemma eval_pair (D : Kernels r) (a b : TestPacket r) :
    (pair a b).eval (packetEval D) = mixed D a b := (mixed_ordered D a b).symm

def positiveForm (a : Probe (Codes r)) : Term r :=
  Expr.sum fun i : a.1 => Expr.sum fun j : a.1 =>
    .mul (.scalar (conj (rationalComplex (a.2 i)) * rationalComplex (a.2 j)))
      (pair (decode i.val) (decode j.val))

theorem positive_form (D : Kernels r) (a : Probe (Codes r)) :
    (Clause.nonnegative (positiveForm a)).Holds (packetEval D) ↔ Testing.positive D a := by
  rw [Clause.nonnegative_iff,positiveForm,Expr.eval_sum]
  apply iff_of_eq
  apply congrArg Nonnegative
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Expr.eval_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Expr.eval,eval_pair]
  rfl

def frameForm (i : Fin n → Index r) (g : Frame) (F : JointTest n) : Term r :=
  Expr.sum fun j : Indices i =>
    .mul (.scalar (∏ k, TensorLabels.coefficient (i k) (j k) g.lin))
      (value (reindex i j) (act n g F))

lemma frame_form (D : Kernels r) (i : Fin n → Index r) (a b : ℕ) :
    (equals (frameForm i (Testing.frame a) (test n b)) (value i (test n b))).Holds (packetEval D) ↔
      Testing.covariant D i a b := by
  rw [equals_iff,frameForm,Expr.eval_sum]
  rfl

abbrev Code (r : Tag → ℕ) :=
  Unit ⊕ Probe (Codes r) ⊕ FrameCodes r ⊕ LocalCodes r ⊕ Codes r

def law : Code r → Test r
  | inl _ => equals (value (n := 0) Fin.elim0 (product 0)) (.scalar 1)
  | inr (inl a) => .nonnegative (positiveForm a)
  | inr (inr (inl ⟨n,i,a,b⟩)) =>
    equals (frameForm i (Testing.frame a) (test n b)) (value i (test n b))
  | inr (inr (inr (inl ⟨_,i,k,a⟩))) =>
    equals (value i (exchange k a).val)
      (value (i ∘ adjacent k) (permute (adjacent k) (exchange k a).val))
  | inr (inr (inr (inr ⟨n,i,a⟩))) => .zero (value i (toPosition n (outside n a).val))

def Laws (r : Tag → ℕ) : Set (Test r) := range (law (r := r))

theorem laws_countable (r : Tag → ℕ) [Countable Tag] : (Laws r).Countable :=
  countable_range _

theorem laws_iff (D : Kernels r) : Models (packetEval D) (Laws r) ↔ Kinematics D := by
  constructor
  · intro h
    have e (q : Code r) := h _ (mem_range_self q)
    have hn (i : Fin 0 → Index r) : D i (product 0) = 1 := by
      rw [show i = Fin.elim0 from funext fun j => Fin.elim0 j]
      exact (equals_iff _ _ _).mp (e (inl ()))
    have hp : KernelPositive (mixed D) :=
      (positive_iff D).mp fun a => (positive_form D a).mp (e (inr (inl a)))
    let X : Data r := ⟨D,hn,hp⟩
    refine ⟨hn,(matrix_mixed D).mpr hp,(covariant_iff X).mp ?_,(Testing.local_iff X).mp ?_,
      (support_iff X).mp ?_⟩
    · exact fun i a b => (frame_form D i a b).mp (e (inr (inr (inl ⟨_,i,a,b⟩))))
    · exact fun i k a => (equals_iff _ _ _).mp (e (inr (inr (inr (inl ⟨_,i,k,a⟩)))))
    · exact fun i a => Clause.zero_iff.mp (e (inr (inr (inr (inr ⟨_,i,a⟩)))))
  rintro h _ ⟨q,rfl⟩
  rcases q with _|a|⟨n,i,a,b⟩|⟨n,i,k,a⟩|⟨n,i,a⟩
  · exact (equals_iff _ _ _).mpr (h.normalized _)
  · exact (positive_form D a).mpr ((positive_iff D).mpr h.data.positive a)
  · exact (frame_form D i a b).mpr (h.covariance _ _ _)
  · exact (equals_iff _ _ _).mpr (h.locality i k _ (exchange k a).2.1 (exchange k a).2.2)
  · exact Clause.zero_iff.mpr (h.spectrum i _ (outside n a).2.1 (outside n a).2.2)

def Trials (B : Envelope r) (P : Set (Test r)) : Prop :=
  Feasible (radius B) (Linear r ∪ (Laws r ∪ P))

theorem trials_iff (B : Envelope r) (P : Set (Test r)) :
    Trials B P ↔ ∃ D : Kernels r, Bounded D B ∧ Kinematics D ∧ Models (packetEval D) P := by
  simp only [Trials,distributions_iff,models_union,laws_iff]

end TensorWightman.QFT.ComponentData.FiniteTests
