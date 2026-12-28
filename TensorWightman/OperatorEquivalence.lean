module

public import TensorWightman.Intertwining

@[expose] public section

/-!
# Reconstruction and unitary uniqueness in operator language

Cyclicity is imposed on the original model. Only the polynomial domains
are intrinsic to the distributions. Larger choices of domains need not
coincide under the unitary.
-/

noncomputable section
open Set Function Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.JointVacuum
open Profile Wightman Reconstruction
open Corr (SpaceTest)

variable {L : Type} [AddCommGroup L] [Module ℂ L]
    {R : Labels L} {S : Distributions L} {M N : Model L}

namespace Model

/-- A vacuum-preserving field intertwiner on the polynomial cores. -/
structure Intertwines (U : M.Space ≃ₗᵢ[ℂ] N.Space) : Prop where
  vacuum : U M.data.o.Ω = N.data.o.Ω
  core : MapsTo U (M.fields.core : Set M.Space) N.fields.core
  field : ∀ (i : L) (f : SpaceTest) (u : M.fields.core) (v : N.fields.core),
    U u = v → U (M.fields.restrictedAt i f u) = N.fields.restrictedAt i f v

namespace Intertwines
variable {U : M.Space ≃ₗᵢ[ℂ] N.Space}

theorem words (h : Intertwines (M := M) (N := N) U) (p : Words L) :
    U (M.ket p) = N.ket p := by
  induction p with
  | nil => exact h.vacuum
  | cons a p ih =>
    exact h.field a.1 a.2 ⟨M.ket p,M.fields.in_core p⟩ ⟨N.ket p,N.fields.in_core p⟩ ih

theorem states (h : Intertwines (M := M) (N := N) U) {n : ℕ} (i : Fin n → L)
    (F : JointTest n) : U (M.state i F) = N.state i F := by
  have he : U.toLinearIsometry.toContinuousLinearMap.comp (M.state i) = N.state i := by
    apply product_ext
    intro f
    rw [ContinuousLinearMap.comp_apply,M.state_product,N.state_product]
    exact h.words _
  exact DFunLike.congr_fun he F

theorem distributions (h : Intertwines (M := M) (N := N) U) {n : ℕ} (i : Fin n → L) :
    M.distribution i = N.distribution i := by
  apply ContinuousLinearMap.ext
  intro F
  change ⟪M.data.o.Ω,M.state i F⟫_ℂ = ⟪N.data.o.Ω,N.state i F⟫_ℂ
  rw [← h.vacuum,← h.states,U.inner_map_map]

end Intertwines

namespace Realizes
variable (h : M.Realizes S R) (k : N.Realizes S R)

theorem intertwines : Intertwines (M := M) (N := N) (h.unitary k) where
  vacuum := h.unitary_vacuum k
  core := h.unitary_core k
  field := by
    intro i f u v hv
    have he : h.coreEquiv k u = v := Subtype.ext hv
    rw [← he]
    exact congrArg (fun w : N.fields.core => w.val) (h.unitary_field k i f u)

include h k in
theorem unique_intertwiner :
    ∃! U : M.Space ≃ₗᵢ[ℂ] N.Space, Intertwines (M := M) (N := N) U :=
  ⟨h.unitary k,h.intertwines k,fun _ he => (h.unique_unitary k).unique he.words (h.unitary_word k)⟩

end Realizes

/-- Two models with the same adjoint on labels are equivalent exactly
when their joint distributions agree. The label action is fixed. -/
theorem distributions_iff_intertwiner (hm : Involutive M.fields.adjointLabel)
    (hn : Involutive N.fields.adjointLabel)
    (am : Cluster.Compatible M.fields R) (an : Cluster.Compatible N.fields R)
    (ha : M.fields.adjointLabel = N.fields.adjointLabel) :
    M.distributions hm = N.distributions hn ↔
      ∃! U : M.Space ≃ₗᵢ[ℂ] N.Space, Intertwines (M := M) (N := N) U := by
  constructor
  · intro he
    have h := M.realizes_distributions hm am
    rw [he] at h
    exact h.unique_intertwiner (N.realizes_distributions hn an)
  · rintro ⟨_,h,_⟩
    exact Distributions.ext ha h.distributions

end Model

/-- Reconstruction for standard joint spacetime data with uniqueness
specified by the fields and the vacuum alone. -/
theorem Distributions.standard_reconstruction (h : S.Standard R) :
    ∃ M : Model L, M.Realizes S R ∧
      ∀ N : Model L, N.Realizes S R →
        ∃! U : M.Space ≃ₗᵢ[ℂ] N.Space, Model.Intertwines (M := M) (N := N) U := by
  obtain ⟨M,hm⟩ := S.standard_iff_realizable.mp h
  exact ⟨M,hm,fun _ hn => hm.unique_intertwiner hn⟩

end TensorWightman.QFT.JointVacuum
