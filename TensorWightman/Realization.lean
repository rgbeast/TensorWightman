module

public import TensorWightman.Locality

@[expose] public section

/-!
# Reconstruction and recovery of all joint spacetime distributions

The interpolating polynomial domain is dense. Equality of scalar
kernels is proved for every test, with no factorization hypothesis.
The translation spectral projections and the vacuum belong to the
constructed model.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.JointVacuum
open Profile Tube Wightman Reconstruction
open Corr (SpaceTest)

variable {L : Type} [AddCommGroup L] [Module ℂ L] {n : ℕ}

/-- A Hilbert-space realization with fields on an invariant domain.
`fields.system` restricts the fields to their cyclic polynomial core. -/
structure Model (L : Type) [AddCommGroup L] [Module ℂ L] where
  Space : Type
  [group : NormedAddCommGroup Space]
  [inner : InnerProductSpace ℂ Space]
  [complete : CompleteSpace Space]
  data : Last.Data Space
  fields : FieldsOn data L

attribute [instance] Model.group Model.inner Model.complete

namespace Model
variable (M : Model L)

def frame (g : M.data.M.G) := Frame.coordinates.symm (M.data.M.coordinates g)

def ket (l : Words L) : M.Space := (M.fields.polynomial l : M.Space)

def state (i : Fin n → L) : JointTest n →L[ℂ] M.Space :=
  (M.fields.system.positions i).comp (toMomentum n).toContinuousLinearMap

def distribution (i : Fin n → L) : JointTest n →L[ℂ] ℂ :=
  (innerSL ℂ M.data.o.Ω).comp (M.state i)

lemma state_product (i : Fin n → L) (f : Fin n → SpaceTest) :
    M.state i (product f) = M.ket (wordAt i f) := by
  have he : System.smear ∘ (transform ∘ f) = f := funext fun k => smear_transform (f k)
  change M.fields.system.positions i (toMomentum n (product f)) = _
  rw [product_momentum,elementary,System.product,System.letters,FieldsOn.same_words,he]
  rfl

lemma distribution_product (i : Fin n → L) (f : Fin n → SpaceTest) :
    M.distribution i (product f) = M.fields.vacuumWord (wordAt i f) := by
  rw [distribution,ContinuousLinearMap.comp_apply,M.state_product]
  rfl

structure Realizes (S : Distributions L) (R : Labels L) : Prop where
  adjoint : M.fields.adjointLabel = S.A
  adjoint_action : ∀ g i, R.onLabel g (S.A i) = S.A (R.onLabel g i)
  action : ∀ g, M.fields.onLabels g = R.onLabel (M.frame g)
  vacuum : ∀ {n : ℕ} (i : Fin n → L), M.distribution i = S.D i

variable {M} {S : Distributions L} {R : Labels L}

namespace Realizes
variable (h : M.Realizes S R)

include h in
lemma word_values : M.fields.vacuumWord = S.words.W := by
  funext l
  have he {n : ℕ} (i : Fin n → L) (f : Fin n → SpaceTest) :
      M.fields.vacuumWord (wordAt i f) = S.words.W (wordAt i f) := by
    rw [← M.distribution_product,h.vacuum,S.on_product]
  simpa only [word_get] using! he (fun j => (l.get j).1) (fun j => (l.get j).2)

/-- Every realization of the joint data realizes exactly the same Gram kernel. -/
def cyclic (h : M.Realizes S R) : Cyclic S.words.kernel M.Space where
  ket := M.ket
  total := M.fields.cyclic
  gram := by
    intro l r
    rw [ket,ket,Original.matrix,h.adjoint,h.word_values]
    rfl

variable {N : Model L}

include h in
theorem unique_unitary (k : N.Realizes S R) :
    ∃! U : M.Space ≃ₗᵢ[ℂ] N.Space, ∀ l, U (M.ket l) = N.ket l :=
  h.cyclic.unitary k.cyclic

def unitary (h : M.Realizes S R) (k : N.Realizes S R) : M.Space ≃ₗᵢ[ℂ] N.Space :=
  h.cyclic.identify k.cyclic

lemma unitary_word (k : N.Realizes S R) (l : Words L) :
    h.unitary k (M.ket l) = N.ket l := h.cyclic.identify_word k.cyclic l

/-- Unitarity extends from polynomial vectors to full Schwartz-smeared states. -/
theorem unitary_state (k : N.Realizes S R) (i : Fin n → L) (F : JointTest n) :
    h.unitary k (M.state i F) = N.state i F := by
  have he : (h.unitary k).toLinearIsometry.toContinuousLinearMap.comp (M.state i) =
      N.state i := by
    apply product_ext
    intro f
    rw [ContinuousLinearMap.comp_apply,M.state_product,N.state_product]
    exact h.unitary_word k _
  exact DFunLike.congr_fun he F

end Realizes
end Model

namespace Distributions
variable (S : Distributions L) {R : Labels L}

/-- Positivity supplies the Hilbert completion. All other ingredients
are constructed from the joint distribution axioms. -/
def reconstruct (h : S.Axioms R) : Model L where
  Space := S.words.Hilbert
  data := Functionals.physical (S.conditions h)
  fields := Functionals.observables (S.conditions h)

theorem recovers_momentum (h : S.Axioms R) (i : Fin n → L) :
    kernel (S.conditions h) i = S.momentum i :=
  S.family.recovery (S.conditions h) i

theorem recovers_spacetime (h : S.Axioms R) (i : Fin n → L) :
    (S.reconstruct h).distribution i = S.D i := by
  apply ContinuousLinearMap.ext
  intro F
  change kernel (S.conditions h) i (toMomentum n F) = _
  rw [S.recovers_momentum h]
  exact congrArg (S.D i) (position_momentum F)

theorem realizes (h : S.Axioms R) : (S.reconstruct h).Realizes S R where
  adjoint := rfl
  adjoint_action := h.covariant.1
  action := fun _ => rfl
  vacuum := S.recovers_spacetime h

lemma strong_translations (h : S.Axioms R) (u : (S.reconstruct h).Space) :
    Continuous (fun x => (S.reconstruct h).data.M.shift x u) :=
  S.words.space.vectors.strong_translation (S.conditions h) u

/-- The joint distribution is insensitive even to derivatives normal
to the total-momentum-zero slice. -/
theorem zero_slice (h : S.Axioms R) (i : Fin n → L) {F G : RawTest n}
    (he : ∀ p ∈ causal n, (fun q => F (System.positionsAtZero q)) =ᶠ[𝓝 p]
      (fun q => G (System.positionsAtZero q))) :
    S.momentum i F = S.momentum i G := by
  rw [← S.recovers_momentum h]
  exact slice _ _ he

theorem conserved_support (h : S.Axioms R) (i : Fin n → L) (F : RawTest n)
    (hz : ∀ p : Points n, ∑ j, p j = 0 → Lists.sums p ∈ causal n →
      ⇑F =ᶠ[𝓝 p] (fun _ => 0)) : S.momentum i F = 0 := by
  rw [← S.recovers_momentum h]
  exact support _ _ F hz

/-- Existence from joint data and uniqueness on the cyclic states. -/
theorem reconstruction (h : S.Axioms R) :
    ∃ M : Model L, M.Realizes S R ∧
      ∀ N : Model L, N.Realizes S R →
        ∃! U : M.Space ≃ₗᵢ[ℂ] N.Space, ∀ l, U (M.ket l) = N.ket l :=
  ⟨S.reconstruct h,S.realizes h,fun _ k => (S.realizes h).unique_unitary k⟩

end Distributions
end TensorWightman.QFT.JointVacuum
