module

public import TensorWightman.JointCovariance

@[expose] public section

/-!
# Operators with formal adjoints are determined on a total set

On a common invariant domain these operators are stable under
composition and finite linear combinations. Equality can be tested
on the polynomial vectors, with no graph norm assumption.
-/

noncomputable section
open Function Set
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.OperatorTheory
open Profile Tube Reconstruction JointVacuum
open ComponentData (ComponentList TestPacket packetStar elementaryPacket)
open Fields (Index)
open Corr (SpaceTest)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {D : Submodule ℂ E} {A B : D →ₗ[ℂ] D} {I : Type}

/-- The Hilbert adjoint on each test vector can be represented in the same domain. -/
def Adjointable (A : D →ₗ[ℂ] D) : Prop :=
  ∀ y : D, ∃ z : D, ∀ x : D, ⟪(A x : E),(y : E)⟫_ℂ = ⟪(x : E),(z : E)⟫_ℂ

namespace Adjointable

theorem comp (h : Adjointable A) (k : Adjointable B) : Adjointable (A.comp B) := by
  intro y
  obtain ⟨v,hv⟩ := h y
  obtain ⟨z,hz⟩ := k v
  exact ⟨z,fun x => (hv (B x)).trans (hz x)⟩

theorem smul (h : Adjointable A) (c : ℂ) : Adjointable (c • A) := by
  intro y
  obtain ⟨z,hz⟩ := h y
  exact ⟨conj c • z,fun x => by rw [LinearMap.smul_apply,Submodule.coe_smul_of_tower,
    Submodule.coe_smul_of_tower,inner_smul_left,inner_smul_right,hz]⟩

theorem sum [Fintype I] {T : I → D →ₗ[ℂ] D} (h : ∀ i, Adjointable (T i)) :
    Adjointable (∑ i, T i) := by
  intro y
  choose z hz using fun i => h i y
  refine ⟨∑ i, z i,fun x => ?_⟩
  rw [LinearMap.sum_apply,Submodule.coe_sum,Submodule.coe_sum,inner_sum,sum_inner]
  exact Finset.sum_congr rfl fun i _ => hz i x

theorem zero : Adjointable (0 : D →ₗ[ℂ] D) :=
  fun _ => ⟨0,fun _ => by simp⟩

theorem ext (h : Adjointable A) (k : Adjointable B)
    (hd : Dense (D : Set E)) (a : I → D) (ha : Last.Total (fun i => (a i : E)))
    (he : ∀ i, A (a i) = B (a i)) : A = B := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  apply Products.ext hd
  intro y
  obtain ⟨z,hz⟩ := h y
  obtain ⟨w,hw⟩ := k y
  have hzw : (z : E) = (w : E) := by
    apply sub_eq_zero.mp
    apply ha.test
    intro i
    rw [inner_sub_right,← hz,← hw,he,sub_self]
  conv_lhs => rw [← inner_conj_symm]
  conv_rhs => rw [← inner_conj_symm]
  rw [hz,hw,hzw]

end Adjointable

namespace System
variable {Tag : Type} {r : Tag → ℕ} (X : System r)

def poly (l : ComponentList r) : X.core := ⟨X.ket l,X.ket_mem l⟩

def basisVector (l : ComponentList r) : X.borchers := ⟨X.ket l,X.core_borchers (X.ket_mem l)⟩

lemma basisVector_eq (l : ComponentList r) : X.basisVector l = X.state (elementaryPacket l) :=
  Subtype.ext (X.elementary l).symm

lemma basis_total : Last.Total (fun l => (X.basisVector l : X.E)) := X.cyclic

theorem act_adjointable (a : TestPacket r) : Adjointable (X.act a) :=
  fun y => ⟨X.act (packetStar a) y,fun x => X.act_pair a x y⟩

theorem operator_adjointable (l : ComponentList r) : Adjointable (X.operator l) :=
  fun y => ⟨X.operator (ComponentData.adjointList l) y,fun x => X.operator_pair l x y⟩

def transport (g : Frame) : X.borchers →ₗ[ℂ] X.borchers :=
  ((X.S.U g).toLinearMap.comp X.borchers.subtype).codRestrict X.borchers
    (fun x => X.borchers_invariant g x.2)

lemma transport_apply (g : Frame) (v : X.borchers) :
    (X.transport g v : X.E) = X.S.U g v := rfl

lemma transport_adjointable (g : Frame) : Adjointable (X.transport g) :=
  fun y => ⟨X.transport g⁻¹ y,fun x => (X.S.toVacuumAction.unitary g).inner_map_eq_flip x y⟩

theorem test_on_words {A B : X.borchers →ₗ[ℂ] X.borchers} (ha : Adjointable A)
    (hb : Adjointable B) (he : ∀ l, A (X.basisVector l) = B (X.basisVector l)) : A = B :=
  ha.ext hb X.borchers_dense X.basisVector X.basis_total he

lemma act_original (a : TestPacket r) (x : X.borchers) (y : X.domain)
    (hx : (x : X.E) ∈ X.core) (he : (x : X.E) = y) :
    (X.act a x : X.E) = X.joint y a.labels a.test := by
  let u : X.core := ⟨x,hx⟩
  have hy : ⟨u,X.core_le u.2⟩ = y := Subtype.ext he
  rw [← hy,← X.polynomial_apply]
  exact (X.packetOperator a).closure.mem_graph_snd_inj (X.act_graph a x)
    (LinearPMap.le_graph_of_le (X.packetOperator a).le_closure
      ((X.packetOperator a).mem_graph u)) rfl

lemma act_elementary (l k : ComponentList r) :
    X.act (elementaryPacket l) (X.basisVector k) = X.basisVector (l ++ k) := by
  rw [X.basisVector_eq,X.basisVector_eq,X.act_state,ComponentData.elementary_append]

end System
end TensorWightman.QFT.OperatorTheory
