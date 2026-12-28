module

public import TensorWightman

@[expose] public section

/-!
# A scalar, a vector and a rank-two field in one reconstruction

The input family may contain mixed correlation functions. The
hypotheses below do not specify a dynamical theory.
-/

set_option autoImplicit false
noncomputable section
open TensorWightman TensorWightman.QFT
open Reconstruction ComponentData JointVacuum
open Fields (Index)
open TensorLabels (Space component)
open scoped Real

namespace Client

inductive Species
  | scalar
  | current
  | tensor
  deriving DecidableEq

def rank : Species → ℕ
  | .scalar => 0
  | .current => 1
  | .tensor => 2

variable {X : Data rank}

example (h : X.Axioms) :
    ∃ M : Model (Space rank), X.Represents M ∧
      Continuous (fun p : Frame × M.Space => M.poincare p.1 p.2) ∧
      ∀ N : Model (Space rank), X.Represents N →
        ∃! U : M.Space ≃ₗᵢ[ℂ] N.Space, Model.Intertwines (M := M) (N := N) U :=
  Data.reconstruction h

def triple : Fin 3 → Index rank :=
  ![⟨.tensor,![0,1]⟩,⟨.scalar,Fin.elim0⟩,⟨.current,![2]⟩]

example (h : X.Axioms) (F : JointTest 3) :
    (Data.model h).distribution (component ∘ triple) F = X.D triple F :=
  DFunLike.congr_fun (Data.recovery h triple) F

example (h : X.Axioms) :
    (Data.model h).data.J.projection Last.futureSetᶜ = 0 :=
  (Data.model h).data.positiveEnergy

example (h : X.Axioms) (u : (Data.model h).Space)
    (hu : ∀ x, (Data.model h).data.M.shift x u = u) :
    ∃ c : ℂ, c • (Data.model h).data.o.Ω = u :=
  (Data.model h).data.uniqueVacuum u hu

end Client
