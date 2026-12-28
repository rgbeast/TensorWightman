module

public import TensorWightman.ComponentSlots

@[expose] public section

/-!
# Positivity on component packets suffices

An input label is just a species and a tuple of indices. We form a
Gram space of these packets and extend the vector in each label.
The Gram identity then proves positivity for all linear combinations
of labels, including sums that mix arities.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.ComponentData
open Fields (Index)
open TensorLabels (Space component adjoint)
open JointVacuum (JointTest PositionPacket Distributions product spatialPairing cross)
open Reconstruction
open Lists (Cut)

variable {n m : ℕ} {Tag : Type} {r : Tag → ℕ}

abbrev Kernels (r : Tag → ℕ) :=
  ∀ {n : ℕ}, (Fin n → Index r) → JointTest n →L[ℂ] ℂ

def mixed (D : Kernels r) (a b : PositionPacket (Index r)) : ℂ :=
  let C := Cut.atLength a.size b.size
  D (C.join a.labels b.labels) (cross C a.test b.test)

/-- The input does not contain a label module or any multilinear maps. -/
structure Data (r : Tag → ℕ) where
  D : Kernels r
  normalized : ∀ i : Fin 0 → Index r, D i (product 0) = 1
  positive : KernelPositive (mixed D)

def evaluation (F : JointTest n) : (JointTest n →L[ℂ] ℂ) →ₗ[ℂ] ℂ where
  toFun T := T F
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

namespace Data
variable (X : Data r)

def lifted (i : Fin n → Space r) : JointTest n →L[ℂ] ℂ :=
  extend (fun j => X.D j) i

lemma lifted_component (i : Fin n → Index r) : X.lifted (component ∘ i) = X.D i :=
  extend_component _ i

lemma slots (F : JointTest n) :
    Slots (RingHom.id ℂ) (fun i => X.lifted i F) :=
  (multilinear_slots (extend (fun j : Fin n → Index r => X.D j))).post
    (evaluation F)

def vector (F : JointTest n) :
    MultilinearMap ℂ (fun _ : Fin n => Space r) X.positive.realize.Space :=
  extend (fun i => X.positive.realize.vectors.ket ⟨n,i,F⟩)

lemma vector_component (F : JointTest n) (i : Fin n → Index r) :
    X.vector F (component ∘ i) = X.positive.realize.vectors.ket ⟨n,i,F⟩ :=
  extend_component _ i

def pair (F : JointTest n) (G : JointTest m) (u : Fin n → Space r)
    (v : Fin m → Space r) : ℂ :=
  let C := Cut.atLength n m
  X.lifted (C.join (adjoint r ∘ u) v) (cross C F G)

lemma pair_component (F : JointTest n) (G : JointTest m)
    (i : Fin n → Index r) (j : Fin m → Index r) :
    X.pair F G (component ∘ i) (component ∘ j) = mixed X.D ⟨n,i,F⟩ ⟨m,j,G⟩ := by
  have ha : adjoint r ∘ (component ∘ i) = component ∘ i :=
    funext fun k => TensorLabels.hermitian (i k)
  dsimp only [pair]
  rw [ha,← JointVacuum.map_join,X.lifted_component]
  rfl

lemma pair_left (F : JointTest n) (G : JointTest m) (v : Fin m → Space r) :
    Slots (starRingEnd ℂ) (fun u => X.pair F G u v) :=
  ((X.slots (cross (Cut.atLength n m) F G)).left (Cut.atLength n m) v).pre (adjoint r)

lemma pair_right (F : JointTest n) (G : JointTest m) (u : Fin n → Space r) :
    Slots (RingHom.id ℂ) (X.pair F G u) :=
  (X.slots (cross (Cut.atLength n m) F G)).right (Cut.atLength n m) (adjoint r ∘ u)

theorem gram (F : JointTest n) (G : JointTest m) (u : Fin n → Space r) (v : Fin m → Space r) :
    X.pair F G u v = ⟪X.vector F u,X.vector G v⟫_ℂ := by
  refine (X.pair_left F G v).ext ((multilinear_slots (X.vector F)).post_star
    ((innerSL ℂ).flip (X.vector G v)).toLinearMap) (fun i => ?_) u
  change X.pair F G (component ∘ i) v = ⟪X.vector F (component ∘ i),X.vector G v⟫_ℂ
  rw [X.vector_component]
  let a : PositionPacket (Index r) := ⟨n,i,F⟩
  refine (X.pair_right F G (component ∘ i)).ext ((multilinear_slots (X.vector G)).post
    (innerSL ℂ (X.positive.realize.vectors.ket a)).toLinearMap) (fun j => ?_) v
  change X.pair F G (component ∘ i) (component ∘ j) =
    ⟪X.positive.realize.vectors.ket a,X.vector G (component ∘ j)⟫_ℂ
  rw [X.vector_component,X.pair_component,X.positive.realize.vectors.gram]

theorem positive_lifted : KernelPositive (spatialPairing (fun {_} i => X.lifted i) (adjoint r)) := by
  let f (p : PositionPacket (Space r)) := X.vector p.test p.labels
  have he : spatialPairing (fun {_} i => X.lifted i) (adjoint r) =
      fun a b => ⟪f a,f b⟫_ℂ := funext fun a => funext fun b => X.gram _ _ _ _
  rw [he]
  exact Original.positive f

def distributions : Distributions (Space r) where
  D := X.lifted
  A := adjoint r
  involution := TensorLabels.involutive r
  linear := fun {_} => multilinear_slots (extend (fun i => X.D i))
  normalized := by
    change X.lifted (0 : Fin 0 → Space r) (product 0) = 1
    let e : Fin 0 → Index r := Fin.elim0
    rw [show (0 : Fin 0 → Space r) = component ∘ e from funext fun i => Fin.elim0 i,
      X.lifted_component]
    exact X.normalized e
  positive := X.positive_lifted

theorem recovers (i : Fin n → Index r) : X.distributions.D (component ∘ i) = X.D i :=
  X.lifted_component i

end Data
end TensorWightman.QFT.ComponentData
