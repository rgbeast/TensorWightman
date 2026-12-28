module

public import TensorWightman.OperatorIdentity

@[expose] public section

/-!
# Finite-order tests of local polynomial identities

A degree-k local polynomial vanishes with arbitrary spectators exactly
when its vacuum square norm vanishes. The latter uses correlations of
order at most 2k. Thus equality through this finite order transports
the identity between theories, without matching their higher moments.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT
open Profile Tube Reconstruction JointVacuum
open ComponentData (ComponentList TestPacket Kernels read adjointList WightmanAxioms)

variable {Tag : Type} {r : Tag → ℕ} {D B : Kernels r} {I : Type} [Fintype I]
  {p : I → ComponentList r} {c : I → ℂ} {d : ℕ}

namespace ComponentData

def SameThrough (D B : Kernels r) (d : ℕ) : Prop :=
  ∀ {n : ℕ}, n ≤ d → ∀ i : Fin n → Fields.Index r, D i = B i

lemma SameThrough.symm (h : SameThrough D B d) : SameThrough B D d :=
  fun hn i => (h hn i).symm

lemma SameThrough.read_eq (h : SameThrough D B d) (l : ComponentList r) (hl : l.length ≤ d) :
    read D l = read B l := by
  exact DFunLike.congr_fun (h hl (fun j => (l.get j).1)) (product (fun j => (l.get j).2))

def Identity (D : Kernels r) (p : I → ComponentList r) (c : I → ℂ) : Prop :=
  ∀ l m : ComponentList r, ∑ i, c i * read D (l ++ p i ++ m) = 0

def squareNorm (D : Kernels r) (p : I → ComponentList r) (c : I → ℂ) : ℂ :=
  ∑ i, conj (c i) * ∑ j, c j * read D (adjointList (p i) ++ p j)

theorem Identity.zero (h : Identity D p c) : squareNorm D p c = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  have he := h (adjointList (p i)) []
  simp only [List.append_nil] at he
  rw [he,mul_zero]

theorem SameThrough.square_eq (h : SameThrough D B d)
    (hp : ∀ i j, (p i).length + (p j).length ≤ d) (c : I → ℂ) :
    squareNorm D p c = squareNorm B p c := by
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (conj (c i) * ·)
  apply Finset.sum_congr rfl
  intro j _
  apply congrArg (c j * ·)
  apply h.read_eq
  simpa only [List.length_append,adjointList,List.length_map,List.length_reverse] using! hp i j

end ComponentData

namespace OperatorTheory.System
variable (X : System r)

lemma ket_operator (l : ComponentList r) : X.ket l = (X.operator l X.Ω : X.E) := by
  rw [X.operator_apply]
  rfl

namespace Matches
variable {X} (h : X.Matches D)
include h

theorem gram (l m : ComponentList r) :
    ⟪X.ket l,X.ket m⟫_ℂ = read D (adjointList l ++ m) := by
  rw [← h.values,expectation,X.ket_operator,X.ket_operator,X.ket_operator,
    X.operator_pair,X.operator_append]
  rfl

theorem square (p : I → ComponentList r) (c : I → ℂ) :
    ComponentData.squareNorm D p c = ⟪∑ i, c i • X.ket (p i),∑ i, c i • X.ket (p i)⟫_ℂ := by
  rw [sum_inner]
  simp only [ComponentData.squareNorm,inner_smul_left,inner_sum,inner_smul_right,h.gram,
    Finset.mul_sum,mul_left_comm]

theorem spectators (hz : ∀ x, ∑ i, c i • (X.operator (p i) x : X.E) = 0) :
    ComponentData.Identity D p c := by
  intro l m
  let v := X.operator m X.Ω
  let T : X.domain →ₗ[ℂ] ℂ := (innerSL ℂ X.S.Ω).toLinearMap.comp
    (X.domain.subtype.comp (X.operator l))
  have he : ∑ i, c i • X.operator (p i) v = 0 := by
    apply Subtype.ext
    rw [Submodule.coe_sum,Submodule.coe_zero]
    simpa only [Submodule.coe_smul_of_tower] using! hz v
  have hh := congrArg T he
  rw [map_sum,map_zero] at hh
  refine Eq.trans (Finset.sum_congr rfl (fun i _ => ?_)) hh
  rw [← h.values,expectation,X.ket_operator,X.operator_append,X.operator_append,map_smul]
  rfl

theorem operator_iff (hp : ∀ i, Cluster.Compact (p i)) :
    (∀ x, ∑ i, c i • (X.operator (p i) x : X.E) = 0) ↔ ComponentData.Identity D p c := by
  refine ⟨h.spectators,fun he => ?_⟩
  have hz := he.zero
  rw [h.square,inner_self_eq_zero] at hz
  exact (X.polynomial_separating c p hp).mpr hz

end Matches
end OperatorTheory.System

namespace ComponentData

theorem WightmanAxioms.identity_iff (h : WightmanAxioms D) (hp : ∀ i, Cluster.Compact (p i)) :
    Identity D p c ↔ squareNorm D p c = 0 := by
  have hm := OperatorTheory.onCore_matches h.represents
  rw [← hm.operator_iff hp,OperatorTheory.System.polynomial_separating _ _ _ hp,
    hm.square,inner_self_eq_zero]

theorem SameThrough.identities (h : SameThrough D B d) (hd : WightmanAxioms D)
    (hb : WightmanAxioms B) (hp : ∀ i, Cluster.Compact (p i))
    (hl : ∀ i j, (p i).length + (p j).length ≤ d) :
    Identity D p c ↔ Identity B p c := by
  rw [hd.identity_iff hp,hb.identity_iff hp,h.square_eq hl]

end ComponentData
end TensorWightman.QFT
