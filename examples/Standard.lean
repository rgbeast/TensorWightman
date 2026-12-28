module

public import TensorWightman

@[expose] public section

/-!
# Starting from scalar joint distributions

Each statement uses the external interface, with no choice of a word
functional, inner product or spectral resolution in the input.
-/

set_option autoImplicit false
noncomputable section
open TensorWightman TensorWightman.QFT
open Reconstruction ComponentData JointVacuum OperatorTheory
open Fields (Index)
open TensorLabels (Space component)
open scoped Real

namespace StandardClient
variable {Tag : Type} {r : Tag → ℕ} {D : Kernels r}

example (h : WightmanAxioms D) {n : ℕ} (i : Fin n → Index r) (F : JointTest n) :
    h.reconstruct.distribution (component ∘ i) F = D i F :=
  DFunLike.congr_fun (h.joint_recovery i) F

example [Countable Tag] (h : WightmanAxioms D) :
    TopologicalSpace.SeparableSpace h.reconstruct.Space := h.separable

example : WightmanAxioms D ↔ ∃ X : System r, X.Matches D :=
  OperatorTheory.realization_iff D

example (h : WightmanAxioms D) :
    ∃ X : System r, X.Matches D ∧ X.domain = X.core ∧
      ∀ Y : System r, Y.Matches D → ∃! U : X.E ≃ₗᵢ[ℂ] Y.E, X.Intertwines Y U := by
  obtain ⟨X,hX,_,he,hu⟩ := OperatorTheory.reconstruction h
  exact ⟨X,hX,he.symm,hu⟩

variable {X Y : System r}

-- Equality on product tests in a single lab fixes all translation generators.
example {V : Set H4} (hv : IsOpen V) (hne : V.Nonempty) {N : ℕ}
    (h : System.LocalAgreement X Y V N) :
    ∃ U : X.E ≃ₗᵢ[ℂ] Y.E, ∀ v x y,
      (x,y) ∈ (X.S.data.generator v).graph ↔
      (U x,U y) ∈ (Y.S.data.generator v).graph := by
  obtain ⟨U,hu,_⟩ := (System.local_iff_unitary hv hne N).mp h
  exact ⟨U,hu.generator⟩

-- The operator formulation derives the full tempered distribution on joint tests.
example (h : X.Matches D) {n : ℕ} (i : Fin n → Index r) :
    X.kernels i = D i := by
  rw [h.recovery]

end StandardClient
