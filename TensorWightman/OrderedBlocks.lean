module

public import TensorWightman.ComponentCluster

@[expose] public section

/-!
# Ordered blocks and adjoints of joint tests

The explicit coordinate formulas here fix the order of the two blocks.
`tensor` uses concatenation in the ordinary order. In the positive
kernel its left input is `daggerTest`, which reverses and conjugates.
Neither operation negates a spacetime point.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.JointVacuum
open Profile Tube Wightman Reconstruction
open Lists (Cut)
open Corr (SpaceTest)

variable {n m d : ℕ} {X : Type}

lemma rev_ofFn (a : Fin n → X) :
    List.ofFn (a ∘ Fin.rev) = (List.ofFn a).reverse := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ',List.ofFn_succ (f := a),List.reverse_cons,List.concat_eq_append]
    simpa only [Function.comp_def,Fin.rev_castSucc,Fin.rev_last] using!
      congrArg (fun l => l ++ [a 0]) (ih (fun i => a i.succ))

lemma join_ofFn (C : Cut n m d) (i : Fin n → X) (j : Fin m → X) :
    List.ofFn (C.join i j) = (List.ofFn i).reverse ++ List.ofFn j := by
  induction C with
  | start => simp [Cut.join]
  | step D ih =>
    rw [Cut.join,ih,List.ofFn_succ (f := i),List.reverse_cons,List.ofFn_succ (f := Fin.cons (i 0) j)]
    simp only [Fin.cons_zero,Fin.cons_succ,List.append_assoc,List.singleton_append]
    rfl

theorem join_order (C : Cut n m (n+m)) (i : Fin n → X) (j : Fin m → X) :
    C.join i j = Fin.append (i ∘ Fin.rev) j := by
  apply List.ofFn_injective
  rw [join_ofFn,List.ofFn_fin_append,rev_ofFn]

lemma rev_twice (i : Fin n → X) : (i ∘ Fin.rev) ∘ Fin.rev = i := by
  ext k
  simp

lemma join_forward (C : Cut n m (n+m)) (i : Fin n → X) (j : Fin m → X) :
    C.join (i ∘ Fin.rev) j = Fin.append i j := by rw [join_order,rev_twice]

lemma blocks_join (C : Cut n m d) (x : Positions d) :
    C.join (blocks C x).1 (blocks C x).2 = x := by
  induction C with
  | start m => rw [Cut.join,blocks_start]
  | step D ih =>
    rw [blocks_step,Cut.join]
    simp only [Fin.tail_cons,Fin.cons_zero,Fin.cons_self_tail]
    exact ih x

theorem blocks_left (C : Cut n m (n+m)) (x : Positions (n+m)) :
    (blocks C x).1 ∘ Fin.rev = x ∘ Fin.castAdd m := by
  have h := blocks_join C x
  rw [join_order] at h
  funext k
  exact (Fin.append_left _ _ k).symm.trans (congrFun h _)

theorem blocks_right (C : Cut n m (n+m)) (x : Positions (n+m)) :
    (blocks C x).2 = x ∘ Fin.natAdd n := by
  have h := blocks_join C x
  rw [join_order] at h
  funext k
  exact (Fin.append_right _ _ k).symm.trans (congrFun h _)

/-- The involution on bosonic joint spacetime tests. -/
def daggerTest (n : ℕ) : JointTest n →L⋆[ℂ] JointTest n :=
  System.sharp.comp (permute Fin.revPerm)

theorem dagger_apply (F : JointTest n) (x : Positions n) :
    daggerTest n F x = conj (F (x ∘ Fin.rev)) := rfl

lemma dagger_twice (F : JointTest n) : daggerTest n (daggerTest n F) = F := by
  apply SchwartzMap.ext
  intro x
  rw [dagger_apply,dagger_apply,rev_twice,starRingEnd_self_apply]

/-- Tensor product of two arbitrary multivariable Schwartz tests. -/
def tensor (F : JointTest n) (G : JointTest m) : JointTest (n+m) :=
  cross (Cut.atLength n m) (daggerTest n F) G

theorem tensor_apply (F : JointTest n) (G : JointTest m) (x : Positions (n+m)) :
    tensor F G x = F (x ∘ Fin.castAdd m) * G (x ∘ Fin.natAdd n) := by
  rw [tensor,cross_apply,dagger_apply,starRingEnd_self_apply,blocks_left,blocks_right]

lemma cross_order (F : JointTest n) (G : JointTest m) :
    cross (Cut.atLength n m) F G = tensor (daggerTest n F) G := by
  rw [tensor,dagger_twice]

lemma tensor_products (f : Fin n → SpaceTest) (g : Fin m → SpaceTest) :
    tensor (product f) (product g) = product (Fin.append f g) := by
  apply SchwartzMap.ext
  intro x
  simp only [tensor_apply,product_apply,Fin.prod_univ_add,
    Fin.append_left,Fin.append_right,comp_apply]

end TensorWightman.QFT.JointVacuum
