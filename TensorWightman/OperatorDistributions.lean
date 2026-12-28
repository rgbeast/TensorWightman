module

public import TensorWightman.OperatorFields

@[expose] public section

/-!
# Equivalence with joint component distributions

Both input languages here use component indices. The comparison tests
only products of single-variable Schwartz functions. Joint recovery,
the spectrum on all states, and the equivalence follow in every arity.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.OperatorTheory
open Profile Reconstruction JointVacuum
open TensorLabels (Space component labels)
open ComponentData (Kernels WightmanAxioms ComponentList liftList)
open Fields (Index)
open Corr (SpaceTest)

variable {Tag : Type} {r : Tag → ℕ} {D : Kernels r} {n : ℕ}

lemma lift_at (i : Fin n → Index r) (f : Fin n → SpaceTest) :
    liftList (wordAt i f) = wordAt (component ∘ i) f := by
  simp only [liftList,wordAt,List.map_ofFn]
  rfl

namespace System
variable (X : System r)

def ket (l : ComponentList r) : X.E := polynomial X.field X.Ω l

def expectation (l : ComponentList r) := ⟪X.S.Ω,X.ket l⟫_ℂ

/-- Joint position-space vacuum distributions of the given operators. -/
def kernels : Kernels r := fun {_} i => X.model.distribution (component ∘ i)

/-- A comparison of just the component products. -/
structure Matches (X : System r) (D : Kernels r) : Prop where
  products : ∀ {k : ℕ} (i : Fin k → Index r) (f : Fin k → SpaceTest),
    X.expectation (wordAt i f) = D i (product f)

theorem ket_eq (l : ComponentList r) : X.model.ket (liftList l) = X.ket l :=
  congrArg Subtype.val (extend_polynomial X.Ω X.field l)

lemma vacuum_product (i : Fin n → Index r) (f : Fin n → SpaceTest) :
    X.model.fields.vacuumWord (wordAt (component ∘ i) f) = X.expectation (wordAt i f) := by
  rw [← lift_at]
  change ⟪X.S.Ω,X.model.ket _⟫_ℂ = _
  rw [X.ket_eq]
  rfl

theorem matches_iff : X.Matches D ↔ ComponentData.Represents D X.model := by
  constructor
  · intro h
    refine ⟨rfl,fun _ => rfl,?_⟩
    intro n i f
    rw [X.vacuum_product,h.products]
  intro h
  constructor
  intro n i f
  rw [← X.vacuum_product,h.vacuum]

theorem matches_kernels : X.Matches X.kernels := by
  constructor
  intro k i f
  rw [← X.vacuum_product]
  exact (X.model.distribution_product _ _).symm

theorem axioms : WightmanAxioms X.kernels :=
  (X.matches_iff.mp X.matches_kernels).axioms

variable {X}
namespace Matches
variable (h : X.Matches D)

theorem represents (h : X.Matches D) : ComponentData.Represents D X.model :=
  X.matches_iff.mp h

include h in
theorem recovery : @System.kernels _ r X = @D :=
  funext fun _ => funext fun i => h.represents.recovery i

include h in
theorem axioms : WightmanAxioms D := h.represents.axioms

include h in
theorem values (l : ComponentList r) : X.expectation l = ComponentData.read D l := by
  simpa only [word_get] using! h.products (fun j => (l.get j).1) (fun j => (l.get j).2)

end Matches
end System

variable {M : Model (Space r)} (h : ComponentData.Represents D M)

lemma model_tests (g : Frame) (f : SpaceTest) : M.fields.onTests (M.element g) f = g.onTest f := by
  have he : M.fields.onTests (M.element g) f = (M.frame (M.element g)).onTest f :=
    Cluster.Compatible.tests M.fields _ _
  rw [M.frame_element] at he
  exact he

include h in
lemma model_covariant (g : Frame) (i : Index r) (f : SpaceTest) (v : M.fields.core) :
    M.poincare g (M.fields.restricted (component i) f v : M.Space) =
      ∑ j, TensorLabels.coefficient i j g.lin •
        (M.fields.restricted (component ⟨i.1,j⟩) (g.onTest f)
          ⟨M.poincare g v,M.fields.core_invariant (M.element g) v.2⟩ : M.Space) := by
  rw [← contracted]
  have he := M.fields.system.covariance (M.element g) (component i) f v
  change M.poincare g (M.fields.restricted (component i) f v : M.Space) =
    (M.fields.restricted (M.fields.onLabels (M.element g) (component i))
      (M.fields.onTests (M.element g) f)
      ⟨M.poincare g v,M.fields.core_invariant (M.element g) v.2⟩ : M.Space) at he
  rw [h.action,M.frame_element,model_tests] at he
  exact he

/-- Pass to the cyclic polynomial domain of any realization. -/
def onCore (h : ComponentData.Represents D M) : System r where
  E := M.Space
  S := ofModel h
  domain := M.fields.core
  vacuum := M.fields.omega_core
  field := M.fields.restricted ∘ component
  cyclic := by
    rw [component_core]
    exact M.fields.system.cyclic ▸ M.fields.system.dense
  weak := fun i u v => M.fields.weak (component i) v u
  hermitian := by
    intro i f u v
    have he := M.fields.core_adjoint (component i) f u v
    rw [h.adjoint,TensorLabels.hermitian] at he
    exact he
  invariant := fun g => M.fields.core_invariant (M.element g)
  covariance := model_covariant h
  locality := fun i j f g _ _ hs => M.fields.separated (component i) (component j) f g hs

theorem onCore_ket (l : ComponentList r) :
    (onCore h).ket l = M.ket (liftList l) := by
  refine Eq.trans ?_ (M.fields.same_words (liftList l))
  exact congrArg Subtype.val (lift_polynomial M.fields.restricted
    ⟨M.data.o.Ω,M.fields.omega_core⟩ l).symm

theorem onCore_matches : (onCore h).Matches D := by
  constructor
  intro n i f
  rw [System.expectation,onCore_ket,lift_at]
  exact h.vacuum i f

def reconstruct (w : WightmanAxioms D) : System r := onCore w.represents

theorem realization_iff (D : Kernels r) :
    WightmanAxioms D ↔ ∃ X : System r, X.Matches D :=
  ⟨fun h => ⟨reconstruct h,onCore_matches h.represents⟩,fun ⟨_,h⟩ => h.axioms⟩

end TensorWightman.QFT.OperatorTheory
