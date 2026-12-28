module

public import TensorWightman.DomainProducts

@[expose] public section

/-!
# Operator-valued distributions on all joint spacetime tests

For any vector of the common invariant domain we extend the smeared
product to a Hilbert-valued tempered distribution in all coordinates
together. At fixed test it is a linear operator defined on that domain.
Its values need not lie in the original domain. The proof keeps a prefix
and its formal adjoint during the kernel construction.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.OperatorTheory.System
open Profile Tube Reconstruction JointVacuum
open ComponentData (ComponentList)
open Fields (Index)
open Modulation (Test)
open Corr (SpaceTest)
open Wightman.System (smear adj_continuous)
open TensorLabels (component)

variable {Tag : Type} {r : Tag → ℕ} (X : System r) {n : ℕ}

structure Extension (X : System r) (u : X.domain) (i : Fin n → Index r) where
  map : X.Prefix → Cone.Distribution X.E n
  separated : ∀ (B : X.Prefix) (f : Fin n → Test),
    map B (Lists.simple f) = (B.act (X.letters u i (smear ∘ f)) : X.E)

namespace Extension
variable {X} {u : X.domain} {i : Fin n → Index r} (D : X.Extension u i)

theorem adjoint (B : X.Prefix) (v : X.domain) (F : RawTest n) :
    ⟪(v : X.E),D.map B F⟫_ℂ = ⟪(B.star v : X.E),D.map X.empty F⟫_ℂ := by
  have he : (innerSL ℂ (v : X.E)).comp (D.map B) =
      (innerSL ℂ (B.star v : X.E)).comp (D.map X.empty) := by
    apply Lists.ext
    intro f
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,D.separated,D.separated]
    exact B.pair' v _
  exact congrArg (fun T : RawTest n →L[ℂ] ℂ => T F) he

def attach (B : X.Prefix) (j : Index r) : Test →ₗ[ℂ] RawTest n →L[ℂ] X.E where
  toFun f := D.map (B.push j (smear f))
  map_add' f g := by
    apply Lists.ext
    intro h
    rw [add_apply,D.separated,D.separated,D.separated]
    exact map_add ((B.linear j (X.letters u i (smear ∘ h))).comp smear.toLinearMap) f g
  map_smul' c f := by
    apply Lists.ext
    intro h
    rw [RingHom.id_apply,smul_apply,D.separated,D.separated]
    exact map_smul ((B.linear j (X.letters u i (smear ∘ h))).comp smear.toLinearMap) c f

def pairing (B : X.Prefix) (j : Index r) : Tests.Pairing Four (Points n) X.E where
  A := D.attach B j
  first F := by
    let A : Test →ₗ[ℂ] X.E :=
      { toFun := fun f => D.attach B j f F
        map_add' := by intro f g; simp
        map_smul' := by intro c f; simp }
    apply Products.strong X.dense A
    intro v
    have he : (fun f => ⟪(v : X.E),A f⟫_ℂ) =
        (fun f => ⟪(X.field j (Corr.adj (smear f)) (B.star v) : X.E),
          D.map X.empty F⟫_ℂ) :=
      funext fun f => D.adjoint (B.push j (smear f)) v F
    rw [he]
    exact ((X.strong _ _).comp (adj_continuous.comp smear.continuous)).inner continuous_const

def nil (u : X.domain) (i : Fin 0 → Index r) : X.Extension u i where
  map B := (Lists.origin 0).smulRight (B.act u : X.E)
  separated B f := by
    change Lists.simple f 0 • (B.act u : X.E) = _
    rw [Lists.simple_eval,Finset.prod_of_isEmpty,one_smul]
    simp only [letters,wordAt_zero,polynomial]

def step {j : Fin (n+1) → Index r} (D : X.Extension u (Fin.tail j)) :
    X.Extension u j where
  map B := ((D.pairing B (j 0)).jointMap coords).comp (Lists.peel n)
  separated B f := by
    rw [ContinuousLinearMap.comp_apply,Lists.simple,Lists.peel_pack,
      Tests.Pairing.jointMap_tensor]
    change D.map (B.push (j 0) (smear (f 0))) (Lists.simple (Fin.tail f)) = _
    rw [D.separated,X.cons]
    rfl

end Extension

def extendAt (u : X.domain) : {n : ℕ} → (i : Fin n → Index r) → X.Extension u i
  | 0,i => Extension.nil u i
  | _+1,i => Extension.step (extendAt u (Fin.tail i))

def joint (u : X.domain) (i : Fin n → Index r) : JointTest n →L[ℂ] X.E :=
  ((X.extendAt u i).map X.empty).comp (toMomentum n).toContinuousLinearMap

theorem joint_product (u : X.domain) (i : Fin n → Index r) (f : Fin n → SpaceTest) :
    X.joint u i (product f) = (X.letters u i f : X.E) := by
  have he : smear ∘ (transform ∘ f) = f := funext fun k => smear_transform (f k)
  change (X.extendAt u i).map X.empty (toMomentum n (product f)) = _
  rw [product_momentum,elementary,Extension.separated,he]
  rfl

def operator (l : ComponentList r) : X.domain →ₗ[ℂ] X.domain :=
  match l with
  | [] => LinearMap.id
  | (j,f) :: k => (X.field j f).comp (operator k)

lemma operator_apply (l : ComponentList r) (u : X.domain) :
    X.operator l u = polynomial X.field u l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨j,f⟩ := a
    rw [operator,LinearMap.comp_apply,ih,polynomial]

lemma operator_letters (i : Fin n → Index r) (f : Fin n → SpaceTest) (u : X.domain) :
    X.operator (wordAt i f) u = X.letters u i f := X.operator_apply _ _

def jointMap (i : Fin n → Index r) : X.domain →ₗ[ℂ] JointTest n →L[ℂ] X.E where
  toFun u := X.joint u i
  map_add' u v := by
    apply product_ext
    intro f
    rw [add_apply,X.joint_product,X.joint_product,X.joint_product,
      ← X.operator_letters,← X.operator_letters,← X.operator_letters,map_add,Submodule.coe_add]
  map_smul' c u := by
    apply product_ext
    intro f
    rw [smul_apply,X.joint_product,X.joint_product,
      ← X.operator_letters,← X.operator_letters,map_smul,Submodule.coe_smul_of_tower,RingHom.id_apply]

def jointOperator (i : Fin n → Index r) (F : JointTest n) : X.E →ₗ.[ℂ] X.E :=
  ⟨X.domain,{
    toFun := fun u => X.jointMap i u F
    map_add' := by intro u v; simp
    map_smul' := by intro c v; simp }⟩

lemma joint_apply (i : Fin n → Index r) (F : JointTest n) (u : X.domain) :
    X.jointOperator i F u = X.joint u i F := rfl

lemma joint_vacuum (i : Fin n → Index r) :
    X.joint X.Ω i = X.model.state (component ∘ i) := by
  apply product_ext
  intro f
  refine (X.joint_product _ _ _).trans (Eq.trans ?_ (X.model.state_product (component ∘ i) f).symm)
  rw [← lift_at,X.ket_eq]
  rfl

theorem joint_unique (u : X.domain) (i : Fin n → Index r) :
    ∃! T : JointTest n →L[ℂ] X.E, ∀ f, T (product f) = (X.letters u i f : X.E) :=
  ⟨X.joint u i,X.joint_product u i,fun _ h => product_ext (fun f => (h f).trans
    (X.joint_product u i f).symm)⟩

end TensorWightman.QFT.OperatorTheory.System
