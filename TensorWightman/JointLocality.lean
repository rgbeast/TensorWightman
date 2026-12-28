module

public import TensorWightman.PacketSystem

@[expose] public section

/-!
# Locality of joint field operators

An arbitrary test may correlate all insertion points. Support in
the open set where a selected pair is spacelike separated suffices
for exchange, even for noncompact Schwartz tests. The conclusion
holds on both the original domain and the joint packet domain.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.OperatorTheory.System
open Profile Tube Reconstruction JointVacuum
open ComponentData (ComponentList TestPacket)
open Fields (Index)
open Corr (SpaceTest)
open Wightman (Separate)

variable {Tag : Type} {r : Tag → ℕ} (X : System r) {n : ℕ}

theorem letters_local (x : X.domain) (i : Fin (n+2) → Index r) (k : Fin (n+1))
    (f : Fin (n+2) → SpaceTest) (hs : Separate (f k.castSucc) (f k.succ)) :
    X.letters x i f = X.letters x (i ∘ adjacent k) (f ∘ adjacent k) := by
  rw [← X.operator_letters,← X.operator_letters]
  let a := fun j => (i j,f j)
  change X.operator (List.ofFn a) x = X.operator (List.ofFn (a ∘ adjacent k)) x
  obtain ⟨l,t,he,hf⟩ := split_pair a k
  rw [he,hf,X.operator_append,X.operator_append]
  apply congrArg (X.operator l)
  simp only [a,operator,LinearMap.comp_apply]
  exact X.separated _ _ _ _ hs _

theorem joint_local (x : X.domain) (i : Fin (n+2) → Index r) (k : Fin (n+1))
    (F : JointTest (n+2)) (hs : tsupport F ⊆ spacelike k) :
    X.joint x i F = X.joint x (i ∘ adjacent k) (permute (adjacent k) F) := by
  apply Products.ext X.dense
  intro y
  let T := (innerSL ℂ (y : X.E)).comp
    (X.joint x i - (X.joint x (i ∘ adjacent k)).comp (permute (adjacent k)))
  have he : T F = 0 := by
    apply local_ext k T _ F hs
    intro f _ _ hf
    simp only [T,ContinuousLinearMap.comp_apply,sub_apply,X.joint_product,
      permute_product,X.letters_local x i k f hf,sub_self,map_zero]
  change ⟪(y : X.E),X.joint x i F - X.joint x (i ∘ adjacent k)
    (permute (adjacent k) F)⟫_ℂ = 0 at he
  rw [inner_sub_right] at he
  exact sub_eq_zero.mp he

theorem act_local (i : Fin (n+2) → Index r) (k : Fin (n+1)) (F : JointTest (n+2))
    (hs : tsupport F ⊆ spacelike k) :
    X.act ⟨_,i,F⟩ = X.act ⟨_,i ∘ adjacent k,permute (adjacent k) F⟩ := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rw [← X.jointAction_apply,← X.jointAction_apply]
  exact (DFunLike.congr_fun (X.onPackets_joint x i).symm F).trans
    ((X.onPackets.joint_local x i k F hs).trans
      (DFunLike.congr_fun (X.onPackets_joint x _) _))

end TensorWightman.QFT.OperatorTheory.System
