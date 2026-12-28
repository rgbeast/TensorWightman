module

public import TensorWightman.JointOperators
public import TensorWightman.SpectralTests

@[expose] public section

/-!
# Adjoint and closability for all joint tests

Reversing a list of Hermitian components and conjugating the test
gives a formal adjoint on the original invariant domain. Restriction
to the polynomial domain has the same property.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT
open Profile Tube Reconstruction JointVacuum
open ComponentData (ComponentList adjointList)
open Fields (Index)
open Corr (SpaceTest)

variable {Tag : Type} {r : Tag → ℕ} {n m : ℕ}

namespace JointVacuum

lemma dagger_product (f : Fin n → SpaceTest) :
    daggerTest n (product f) = product (Corr.adj ∘ f ∘ Fin.rev) := by
  apply SchwartzMap.ext
  intro x
  rw [dagger_apply,product_apply,product_apply,map_prod,
    ← Equiv.prod_comp (Fin.revPerm (n := n)) (fun k => conj (f k ((x ∘ Fin.rev) k)))]
  apply Finset.prod_congr rfl
  intro k _
  simp only [comp_apply,Fin.revPerm_apply,Fin.rev_rev]
  rfl

lemma append_at {L : Type} (i : Fin n → L) (j : Fin m → L)
    (f : Fin n → SpaceTest) (g : Fin m → SpaceTest) :
    wordAt (Fin.append i j) (Fin.append f g) = wordAt i f ++ wordAt j g := by
  have he : (fun k => (Fin.append i j k,Fin.append f g k)) =
      Fin.append (fun k => (i k,f k)) (fun k => (j k,g k)) := by
    funext k
    refine Fin.addCases ?_ ?_ k
    · intro a
      simp only [Fin.append_left]
    · intro b
      simp only [Fin.append_right]
  rw [wordAt,he,List.ofFn_fin_append]
  rfl

lemma adjoint_at (i : Fin n → Index r) (f : Fin n → SpaceTest) :
    adjointList (wordAt i f) = wordAt (i ∘ Fin.rev) (Corr.adj ∘ f ∘ Fin.rev) := by
  rw [adjointList,wordAt,← rev_ofFn,List.map_ofFn]
  rfl

end JointVacuum

namespace OperatorTheory.System
variable (X : System r)

lemma operator_append (l k : ComponentList r) (x : X.domain) :
    X.operator (l ++ k) x = X.operator l (X.operator k x) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨i,f⟩ := a
    rw [List.cons_append,operator,operator,LinearMap.comp_apply,LinearMap.comp_apply,ih]

lemma operator_pair (l : ComponentList r) (u v : X.domain) :
    ⟪(X.operator l u : X.E),(v : X.E)⟫_ℂ = ⟪(u : X.E),(X.operator (adjointList l) v : X.E)⟫_ℂ := by
  induction l generalizing v with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨j,f⟩ := a
    have ha : adjointList ((j,f) :: l) = adjointList l ++ [(j,Corr.adj f)] := by
      simp [adjointList]
    rw [ha,X.operator_append,operator,LinearMap.comp_apply,X.hermitian,ih]
    rfl

theorem joint_pair (i : Fin n → Index r) (F : JointTest n) (u v : X.domain) :
    ⟪X.joint u i F,(v : X.E)⟫_ℂ = ⟪(u : X.E),X.joint v (i ∘ Fin.rev) (daggerTest n F)⟫_ℂ := by
  have he : ((innerSL ℂ).flip (v : X.E)).comp (X.joint u i) =
      (innerSL ℂ (u : X.E)).comp ((X.joint v (i ∘ Fin.rev)).comp (daggerTest n)) := by
    apply product_extSL
    intro f
    simp only [ContinuousLinearMap.comp_apply,X.joint_product,dagger_product,
      ← X.operator_letters]
    rw [← adjoint_at]
    exact X.operator_pair _ u v
  exact DFunLike.congr_fun he F

theorem joint_formal (i : Fin n → Index r) (F : JointTest n) :
    (X.jointOperator i F).IsFormalAdjoint (X.jointOperator (i ∘ Fin.rev) (daggerTest n F)) :=
  X.joint_pair i F

theorem joint_closable (i : Fin n → Index r) (F : JointTest n) :
    (X.jointOperator i F).IsClosable :=
  Unbounded.closable (X.joint_formal i F) X.dense

/-- Restrict the smeared operator to the polynomial domain. -/
def onPolynomials (i : Fin n → Index r) (F : JointTest n) : X.E →ₗ.[ℂ] X.E :=
  ⟨X.core,(X.jointOperator i F).toFun.comp (Submodule.inclusion X.core_le)⟩

lemma polynomial_apply (i : Fin n → Index r) (F : JointTest n) (u : X.core) :
    X.onPolynomials i F u = X.joint ⟨u,X.core_le u.2⟩ i F := rfl

theorem polynomial_formal (i : Fin n → Index r) (F : JointTest n) :
    (X.onPolynomials i F).IsFormalAdjoint
      (X.onPolynomials (i ∘ Fin.rev) (daggerTest n F)) :=
  fun u v => X.joint_pair i F ⟨u,X.core_le u.2⟩ ⟨v,X.core_le v.2⟩

theorem polynomial_closable (i : Fin n → Index r) (F : JointTest n) :
    (X.onPolynomials i F).IsClosable :=
  Unbounded.closable (X.polynomial_formal i F) X.cyclic

end OperatorTheory.System
end TensorWightman.QFT
