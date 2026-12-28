module

public import TensorWightman.OperatorEquivalence

@[expose] public section

/-!
# Closability of smeared fields

The polynomial operator and an operator on any larger given
invariant domain are both closable. Adjoint identities on these
domains are inclusions in the Hilbert adjoint. No essential
self-adjointness is assumed or inferred.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT
open Profile Wightman Reconstruction
open Corr (SpaceTest)

variable {L : Type} [AddCommGroup L] [Module ℂ L]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

namespace Unbounded

theorem adjoint_closed (T : E →ₗ.[ℂ] E) (ht : Dense (T.domain : Set E)) :
    T.adjoint.IsClosed := by
  have he : (T.adjoint.graph : Set (E × E)) =
      ⋂ x : T.domain, {p : E × E | ⟪p.2,(x : E)⟫_ℂ = ⟪p.1,T x⟫_ℂ} := by
    ext p
    rw [SetLike.mem_coe,LinearPMap.mem_graph_iff,mem_iInter]
    constructor
    · rintro ⟨y,hy,hv⟩ x
      change ⟪p.2,(x : E)⟫_ℂ = ⟪p.1,T x⟫_ℂ
      rw [← hy,← hv]
      exact LinearPMap.adjoint_isFormalAdjoint ht y x
    · intro h
      have hy : p.1 ∈ T.adjoint.domain :=
        LinearPMap.mem_adjoint_domain_of_exists p.1 ⟨p.2,h⟩
      exact ⟨⟨p.1,hy⟩,rfl,LinearPMap.adjoint_apply_eq ht _ h⟩
  rw [LinearPMap.IsClosed,he]
  exact isClosed_iInter (fun x => isClosed_eq (continuous_snd.inner continuous_const)
    (continuous_fst.inner continuous_const))

theorem closable {T S : E →ₗ.[ℂ] E} (h : T.IsFormalAdjoint S)
    (hs : Dense (S.domain : Set E)) : T.IsClosable :=
  LinearPMap.isClosable_iff_exists_closed_extension.mpr
    ⟨S.adjoint,adjoint_closed S hs,h.symm.le_adjoint hs⟩

end Unbounded

namespace Wightman.FieldsOn
variable {d : Last.Data E} (F : FieldsOn d L)

def operator (i : L) (f : SpaceTest) : E →ₗ.[ℂ] E :=
  ⟨F.domain,F.domain.subtype.comp (F.field i f)⟩

def coreOperator (i : L) (f : SpaceTest) : E →ₗ.[ℂ] E :=
  ⟨F.core,F.core.subtype.comp (F.restrictedAt i f)⟩

theorem dense_domain : Dense (F.domain : Set E) :=
  Dense.mono (show (F.core : Set E) ⊆ F.domain from F.core_le) F.cyclic

theorem formal (i : L) (f : SpaceTest) :
    (F.operator i f).IsFormalAdjoint (F.operator (F.adjointLabel i) (Corr.adj f)) :=
  F.adjoint i f

theorem formal_core (i : L) (f : SpaceTest) :
    (F.coreOperator i f).IsFormalAdjoint (F.coreOperator (F.adjointLabel i) (Corr.adj f)) :=
  fun u v => F.adjoint i f (F.insert u) (F.insert v)

theorem operator_closable (i : L) (f : SpaceTest) :
    (F.operator i f).IsClosable := Unbounded.closable (F.formal i f) F.dense_domain

theorem core_closable (i : L) (f : SpaceTest) :
    (F.coreOperator i f).IsClosable := Unbounded.closable (F.formal_core i f) F.cyclic

theorem operator_adjoint (i : L) (f : SpaceTest) :
    F.operator (F.adjointLabel i) (Corr.adj f) ≤ (F.operator i f).adjoint :=
  (F.formal i f).le_adjoint F.dense_domain

theorem core_adjoint_le (i : L) (f : SpaceTest) :
    F.coreOperator (F.adjointLabel i) (Corr.adj f) ≤ (F.coreOperator i f).adjoint :=
  (F.formal_core i f).le_adjoint F.cyclic

theorem core_le_operator (i : L) (f : SpaceTest) : F.coreOperator i f ≤ F.operator i f :=
  ⟨F.core_le,fun _ _ h => congrArg (fun u : F.domain => (F.field i f u : E)) (Subtype.ext h)⟩

theorem closure_inclusion (i : L) (f : SpaceTest) :
    (F.coreOperator i f).closure ≤ (F.operator i f).closure :=
  (F.operator_closable i f).closure_mono (F.core_le_operator i f)

end Wightman.FieldsOn
end TensorWightman.QFT
