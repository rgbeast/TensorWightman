module

public import TensorWightman.OrderedAxioms
public import TensorWightman.TensorReconstruction

@[expose] public section

/-!
# Restricting distributions to components

Restriction to the Hermitian component basis inverts multilinear
extension on the nose. This also identifies the correct subspace of
the word presentation for fixed tensor species and adjoint.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.ComponentData
open Profile Tube Reconstruction JointVacuum
open Fields (Index)
open TensorLabels (Space component labels adjoint)

variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}

lemma data_ext {X Y : Data r} (h : ∀ {n : ℕ} (i : Fin n → Index r), X.D i = Y.D i) :
    X = Y := by
  have he : @Data.D _ _ X = @Data.D _ _ Y := funext fun _ => funext fun i => h i
  cases X
  cases Y
  congr

def onBasis (S : Distributions (Space r)) : Kernels r :=
  fun {_} i => S.D (component ∘ i)

def asLinearPacket (a : TestPacket r) : PositionPacket (Space r) :=
  ⟨a.size,component ∘ a.labels,a.test⟩

variable (S : Distributions (Space r)) (ha : S.A = adjoint r)

include ha in
theorem mixed_basis (a b : TestPacket r) :
    mixed (onBasis S) a b = spatialPairing S.D S.A (asLinearPacket a) (asLinearPacket b) := by
  have he : S.A ∘ (component ∘ a.labels) = component ∘ a.labels := by
    rw [ha]
    exact funext fun k => TensorLabels.hermitian _
  simp only [mixed,onBasis,spatialPairing,asLinearPacket,he,map_join]
  rfl

def ofDistributions (ha : S.A = adjoint r) : Data r where
  D := onBasis S
  normalized := by
    intro i
    change S.D (component ∘ i) (product 0) = _
    rw [show component ∘ i = (0 : Fin 0 → Space r) from funext fun k => Fin.elim0 k]
    exact S.normalized
  positive := by
    have he : mixed (onBasis S) = fun a b =>
        spatialPairing S.D S.A (asLinearPacket a) (asLinearPacket b) :=
      funext fun a => funext (mixed_basis S ha a)
    rw [he]
    exact S.positive.pull asLinearPacket

theorem onBasis_extension (X : Data r) : ofDistributions X.distributions rfl = X :=
  data_ext (fun i => X.recovers i)

theorem extension_onBasis : (ofDistributions S ha).distributions = S := by
  refine Distributions.ext ha.symm ?_
  intro n u
  let X := ofDistributions S ha
  have hX : Slots (RingHom.id ℂ) (fun v : Fin n → Space r => X.distributions.D v) :=
    X.distributions.linear
  have hS : Slots (RingHom.id ℂ) (fun v : Fin n → Space r => S.D v) := S.linear
  exact hX.ext hS (fun i => X.recovers i) u

theorem onBasis_axioms : (ofDistributions S ha).Axioms ↔ S.Standard (labels r) := by
  rw [Data.axioms_iff,extension_onBasis]

def fromWords {W : Functionals (Space r)} (ha : W.A = adjoint r)
    (h : Conditions W (labels r)) : Data r :=
  ofDistributions (JointVacuum.extend h) ha

theorem fromWords_axioms {W : Functionals (Space r)} (ha : W.A = adjoint r)
    (h : Conditions W (labels r)) : (fromWords ha h).Axioms :=
  (onBasis_axioms (JointVacuum.extend h) ha).mpr (extend_standard h)

theorem fromWords_eq {W : Functionals (Space r)} (ha : W.A = adjoint r)
    (h : Conditions W (labels r)) : (fromWords ha h).distributions.words = W := by
  erw [fromWords,extension_onBasis (JointVacuum.extend h) ha,extend_words]

/-- Bijection with word functionals having the canonical tensor adjoint. -/
def componentWords (r : Tag → ℕ) :
    {X : Data r // X.Axioms} ≃
    {W : Functionals (Space r) // W.A = adjoint r ∧ Conditions W (labels r)} where
  toFun X := ⟨X.val.distributions.words,rfl,X.val.word_iff.mp X.property⟩
  invFun W := ⟨fromWords W.property.1 W.property.2,fromWords_axioms W.property.1 W.property.2⟩
  left_inv X := by
    apply Subtype.ext
    have he := Distributions.words_injective
      (fromWords_eq (r := r) rfl (X.val.word_iff.mp X.property))
    apply data_ext
    intro n i
    exact (Data.recovers _ i).symm.trans
      ((congrArg (fun T => T.D (component ∘ i)) he).trans (X.val.recovers i))
  right_inv W := Subtype.ext (fromWords_eq W.property.1 W.property.2)

end TensorWightman.QFT.ComponentData
