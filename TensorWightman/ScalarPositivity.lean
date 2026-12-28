module

public import TensorWightman.ScalarCore
public import TensorWightman.PacketAlgebra

@[expose] public section

/-!
# Scalar positivity on finite Borchers sequences

A matrix test may use the same order many times. The converse argument
groups these tests by order before applying positivity of a single
finite sequence. Hermiticity makes its quadratic form real.
-/

noncomputable section
open Set Filter Function Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.Scalar
open Profile Reconstruction JointVacuum
open ComponentData (TestPacket packetStar concatenate packetStar_twice packetStar_concatenate)

variable {W : Family} {n m : ℕ} {I : Type}

structure Sequence where
  tests : ∀ n, JointTest n
  bound : ℕ
  above : ∀ n, bound < n → tests n = 0

def quadratic (W : Family) (F : Sequence) :=
  ∑ n ∈ Finset.range (F.bound + 1), ∑ m ∈ Finset.range (F.bound + 1),
    W (n+m) (tensor (daggerTest n (F.tests n)) (F.tests m))

def Positive (W : Family) : Prop := ∀ F, 0 ≤ (quadratic W F).re

def Hermitian (W : Family) : Prop :=
  ∀ {n : ℕ} (F : JointTest n), W n (daggerTest n F) = conj (W n F)

lemma pair_conj (h : Hermitian W) (p q : Packet) : conj (pair W p q) = pair W q p := by
  let a : TestPacket rank := ⟨p.1,fun _ => label,p.2⟩
  let b : TestPacket rank := ⟨q.1,fun _ => label,q.2⟩
  let K := fun v : TestPacket rank => W v.size v.test
  have he (c : TestPacket rank) : K (packetStar c) = conj (K c) := h c.test
  change conj (K (concatenate (packetStar a) b)) = K (concatenate (packetStar b) a)
  rw [← he,packetStar_concatenate,packetStar_twice]

lemma real_quadratic (h : Hermitian W) (F : Sequence) :
    quadratic W F = ((quadratic W F).re : ℂ) := by
  refine Complex.ext rfl ?_
  rw [Complex.ofReal_im]
  apply Complex.conj_eq_iff_im.mp
  change conj (∑ n ∈ Finset.range (F.bound+1), ∑ m ∈ Finset.range (F.bound+1),
    pair W ⟨n,F.tests n⟩ ⟨m,F.tests m⟩) = _
  simp only [map_sum,pair_conj h]
  rw [Finset.sum_comm]
  rfl

def slot (p : Packet) (n : ℕ) : JointTest n :=
  if he : p.1 = n then he ▸ p.2 else 0

lemma slot_self (p : Packet) : slot p p.1 = p.2 := by simp [slot]

def assemble (s : Finset I) (a : I → Packet) (c : I → ℂ) : Sequence where
  tests n := ∑ i ∈ s, c i • slot (a i) n
  bound := s.sup (fun i => (a i).1)
  above n hn := by
    apply Finset.sum_eq_zero
    intro i hi
    have ht : (a i).1 < n := lt_of_le_of_lt (Finset.le_sup (f := fun j => (a j).1) hi) hn
    simp [slot,ht.ne]

lemma pair_zero_left (W : Family) (n : ℕ) (q : Packet) : pair W ⟨n,0⟩ q = 0 := by
  change W (n+q.1) (tensorLeft q.1 q.2 n (daggerTest n 0)) = 0
  rw [map_zero,map_zero,map_zero]

lemma pair_zero_right (W : Family) (p : Packet) (m : ℕ) : pair W p ⟨m,0⟩ = 0 := by
  change W (p.1+m) (tensorRight (daggerTest p.1 p.2) m 0) = 0
  rw [map_zero,map_zero]

lemma pair_sum_left (W : Family) (s : Finset I) (F : I → JointTest n) (c : I → ℂ)
    (q : Packet) :
    pair W ⟨n,∑ i ∈ s, c i • F i⟩ q =
      ∑ i ∈ s, conj (c i) * pair W ⟨n,F i⟩ q := by
  change W (n+q.1) (tensorLeft q.1 q.2 n (daggerTest n (∑ i ∈ s, c i • F i))) = _
  simp only [map_sum,map_smulₛₗ,smul_eq_mul]
  rfl

lemma pair_sum_right (W : Family) (s : Finset I) (p : Packet) (G : I → JointTest m)
    (c : I → ℂ) :
    pair W p ⟨m,∑ i ∈ s, c i • G i⟩ =
      ∑ i ∈ s, c i * pair W p ⟨m,G i⟩ := by
  change W (p.1+m) (tensorRight (daggerTest p.1 p.2) m (∑ i ∈ s, c i • G i)) = _
  simp only [map_sum,map_smul,smul_eq_mul]
  rfl

lemma collect_left (W : Family) (s : Finset I) (a : I → Packet) (c : I → ℂ) (q : Packet) :
    let F := assemble s a c
    (∑ n ∈ Finset.range (F.bound+1), pair W ⟨n,F.tests n⟩ q) =
      ∑ i ∈ s, conj (c i) * pair W (a i) q := by
  simp only [assemble,pair_sum_left]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_eq_single_of_mem (a i).1 (Finset.mem_range.mpr
    (Nat.lt_succ_of_le (Finset.le_sup (f := fun j => (a j).1) hi))),slot_self]
  intro k _ hk
  rw [slot,dite_eq_right hk.symm,pair_zero_left,mul_zero]

lemma collect_right (W : Family) (s : Finset I) (a : I → Packet) (c : I → ℂ) (p : Packet) :
    let F := assemble s a c
    (∑ n ∈ Finset.range (F.bound+1), pair W p ⟨n,F.tests n⟩) =
      ∑ i ∈ s, c i * pair W p (a i) := by
  simp only [assemble,pair_sum_right]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_eq_single_of_mem (a i).1 (Finset.mem_range.mpr
    (Nat.lt_succ_of_le (Finset.le_sup (f := fun j => (a j).1) hi))),slot_self]
  intro k _ hk
  rw [slot,dite_eq_right hk.symm,pair_zero_right,mul_zero]

theorem assembled (W : Family) (s : Finset I) (a : I → Packet) (c : I → ℂ) :
    quadratic W (assemble s a c) =
      ∑ i ∈ s, ∑ j ∈ s, conj (c i) * c j * pair W (a i) (a j) := by
  let F := assemble s a c
  change (∑ n ∈ Finset.range (F.bound+1), ∑ m ∈ Finset.range (F.bound+1),
    pair W ⟨n,F.tests n⟩ ⟨m,F.tests m⟩) = _
  refine (Finset.sum_congr rfl (fun n _ => collect_right W s a c ⟨n,F.tests n⟩)).trans ?_
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.mul_sum,collect_left W s a c,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem matrix_of_positive (h : Positive W) (hstar : Hermitian W) :
    MatrixPositive (pair W) := by
  intro I s a c
  exact ⟨_,h (assemble s a c),(assembled W s a c).symm.trans (real_quadratic hstar _)⟩

theorem positive_of_matrix (h : MatrixPositive (pair W)) : Positive W := by
  intro F
  obtain ⟨x,hx,e⟩ := h (Finset.range (F.bound + 1)) (fun n => ⟨n,F.tests n⟩) (fun _ => 1)
  simp only [map_one,one_mul] at e
  have he : quadratic W F = (x : ℂ) := e
  rw [he,Complex.ofReal_re]
  exact hx

theorem positive_iff :
    MatrixPositive (pair W) ↔ Positive W ∧ Hermitian W := by
  refine ⟨fun h => ⟨positive_of_matrix h,?_⟩,fun h => matrix_of_positive h.1 h.2⟩
  have hp : KernelPositive (ComponentData.mixed (components W)) := by
    apply (ComponentData.matrix_mixed _).mp
    intro α s a c
    exact h s (fun k => ⟨(a k).size,(a k).test⟩) c
  intro n F
  exact ComponentData.hermiticity hp ⟨n,fun _ => label,F⟩

theorem Axioms.positive_definite (h : Axioms W) : Positive W :=
  positive_of_matrix h.positive

end TensorWightman.QFT.Scalar
