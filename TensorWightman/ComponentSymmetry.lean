module

public import TensorWightman.ComponentPositivity
public import TensorWightman.Equivalence

@[expose] public section

/-!
# Covariance, locality and spectral support on component data

The covariance test is a finite sum over output tensor indices.
Every hypothesis in this file refers to the supplied components.
The abstract label action appears only in the conclusions.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.ComponentData
open Profile Tube Reconstruction JointVacuum
open Fields (Index)
open TensorLabels (Space component labels coefficient)

variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}

abbrev Indices (i : Fin n → Index r) :=
  ∀ k, Fin (r (i k).1) → Fin 4

def reindex (i : Fin n → Index r) (b : Indices i) : Fin n → Index r :=
  fun k => ⟨(i k).1,b k⟩

namespace Data
variable (X : Data r)

/-- Ordinary matrix contraction for all components of a joint test. -/
def transformed (g : Frame) (i : Fin n → Index r) (F : JointTest n) : ℂ :=
  ∑ b : Indices i, (∏ k, coefficient (i k) (b k) g.lin) *
    X.D (reindex i b) (act n g F)

def Covariant : Prop :=
  ∀ {n : ℕ} (g : Frame) (i : Fin n → Index r) (F : JointTest n),
    X.transformed g i F = X.D i F

def Local : Prop :=
  ∀ {n : ℕ} (i : Fin (n+2) → Index r) (k : Fin (n+1)) (F : JointTest (n+2)),
    HasCompactSupport ⇑F → tsupport F ⊆ spacelike k →
    X.D i F = X.D (i ∘ adjacent k) (permute (adjacent k) F)

def Spectrum : Prop :=
  ∀ {n : ℕ} (i : Fin n → Index r), Carriers.OnCompact (conservedCone n)
    ((X.D i).comp (toPosition n).toContinuousLinearMap)

lemma transform_formula (g : Frame) (i : Fin n → Index r) (F : JointTest n) :
    X.lifted ((labels r).onLabel g ∘ (component ∘ i)) (act n g F) =
      X.transformed g i F := by
  let f (k : Fin n) (b : Fin (r (i k).1) → Fin 4) :=
    coefficient (i k) b g.lin • component (r := r) ⟨(i k).1,b⟩
  have hf : (labels r).onLabel g ∘ (component ∘ i) = fun k => ∑ b, f k b :=
    funext fun k => TensorLabels.transform_component g.lin (i k)
  let T := extend (fun a : Fin n → Index r => X.D a)
  change T _ (act n g F) = _
  rw [hf,T.map_sum f,sum_apply]
  apply Finset.sum_congr rfl
  intro b _
  let c := fun k => coefficient (i k) (b k) g.lin
  change T (fun k => c k • (component ∘ reindex i b) k) _ = _
  rw [T.map_smul_univ,smul_apply]
  change (∏ k, c k) • X.lifted (component ∘ reindex i b) _ = _
  rw [X.lifted_component]
  rfl

theorem covariant_iff : X.Covariant ↔ X.distributions.Covariant (labels r) := by
  constructor
  · intro h
    refine ⟨TensorLabels.compatible,?_⟩
    intro n g u F
    refine ((X.slots (act n g F)).pre ((labels r).onLabel g).toLinearMap).ext
      (X.slots F) (fun i => ?_) u
    change X.lifted ((labels r).onLabel g ∘ (component ∘ i)) (act n g F) =
      X.lifted (component ∘ i) F
    rw [X.transform_formula,X.lifted_component,h]
  · intro h n g i F
    rw [← X.transform_formula,← X.lifted_component i]
    exact h.2 g _ F

theorem local_iff : X.Local ↔ X.distributions.LocalCompact := by
  constructor
  · intro h n u k F hc hs
    refine (X.slots F).ext
      ((X.slots (permute (adjacent k) F)).permute (adjacent k)) (fun i => ?_) u
    change X.lifted (component ∘ i) F =
      X.lifted (component ∘ (i ∘ adjacent k)) (permute (adjacent k) F)
    rw [X.lifted_component,X.lifted_component,h i k F hc hs]
  · intro h n i k F hc hs
    rw [← X.recovers i,← X.recovers (i ∘ adjacent k)]
    exact h _ k F hc hs

theorem spectrum_iff : X.Spectrum ↔ X.distributions.SpectrumConserved := by
  constructor
  · intro h n u F hc hs
    refine (X.slots (toPosition n F)).vanish (fun i => ?_) u
    rw [X.lifted_component]
    exact h i F hc hs
  · intro h n i F hc hs
    rw [← X.recovers i]
    exact h _ F hc hs

end Data
end TensorWightman.QFT.ComponentData
