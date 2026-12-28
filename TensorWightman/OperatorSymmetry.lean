module

public import TensorWightman.SpectralTests

@[expose] public section

/-!
# Operator input without a spectral measure

A unitary Poincaré action on a Hilbert space with a distinguished unit
vector. The spectrum condition tests the Fourier transforms of diagonal
translation coefficients. A joint spectral resolution and its uniqueness
on measurable sets are conclusions.
-/

noncomputable section
open MeasureTheory Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT
open Profile Reconstruction JointVacuum Last Last.Bochner

theorem Reconstruction.Frame.continuous_move : Continuous Frame.move :=
  Frame.chart.symm.continuous.comp ((continuous_const (y := Frame.idLin)).prodMk continuous_id)

namespace OperatorTheory

/-- Strong continuity, Poincaré invariance and
uniqueness of the translation invariant vacuum. -/
structure VacuumAction (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  U : Frame → E →L[ℂ] E
  comp : ∀ g h, U (g*h) = (U g).comp (U h)
  norm : ∀ g v, ‖U g v‖ = ‖v‖
  continuous : ∀ v, Continuous (fun g => U g v)
  Ω : E
  unit : ‖Ω‖ = 1
  fixes : ∀ g, U g Ω = Ω
  unique : ∀ v, (∀ x, U (Frame.move x) v = v) → ∃ c : ℂ, c • Ω = v

/-- Forward-cone support is an additional condition on the action. -/
structure Symmetry (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    extends VacuumAction E where
  spectrum : ∀ v, SpectralZero (fun x => ⟪v,U (Frame.move x) v⟫_ℂ) futureSetᶜ

namespace VacuumAction
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable (S : VacuumAction E)

def motion : Motion E where
  G := Frame
  coordinates := Frame.coordinates
  pureTranslation := Frame.move
  onStates := S.U
  composition := S.comp
  unitary := S.norm
  productCoordinates := Frame.product
  translationCoordinates := fun _ => ⟨rfl,rfl⟩

lemma injective (g : Frame) : Injective (S.U g) := by
  intro u v h
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  rw [← S.norm g,map_sub,h,sub_self,norm_zero]

lemma identity (u : E) : S.U 1 u = u := by
  apply S.injective 1
  change (S.U 1).comp (S.U 1) u = _
  rw [← S.comp,one_mul]

/-- The maps prescribed by the action are surjective unitaries. -/
def unitary (g : Frame) : E ≃ₗᵢ[ℂ] E where
  toLinearEquiv := {
    toLinearMap := (S.U g).toLinearMap
    invFun := S.U g⁻¹
    left_inv := fun v => by
      change (S.U g⁻¹).comp (S.U g) v = v
      rw [← S.comp,inv_mul_cancel,S.identity]
    right_inv := fun v => by
      change (S.U g).comp (S.U g⁻¹) v = v
      rw [← S.comp,mul_inv_cancel,S.identity] }
  norm_map' := S.norm g

theorem regular (v : E) : Regular S.motion v :=
  (S.continuous v).comp Frame.continuous_move

end VacuumAction

namespace Symmetry
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (S : Symmetry E)

def data : Data E where
  M := S.motion
  J := (laws S.regular).joint
  o := ⟨S.Ω,S.unit⟩
  spectralRepresentation := (laws S.regular).law
  positiveEnergy := by
    apply ContinuousLinearMap.ext
    intro v
    exact (Cluster.absent future_closed.isOpen_compl S.regular v).mp (S.spectrum v)
  uniqueVacuum := S.unique
  vacuumInvariant := fun x => S.fixes (Frame.move x)

theorem unique_spectral_measure (J : Joint E)
    (h : ∀ u x, charFun (J.diagonal u) x = ⟪u,S.U (Frame.move x) u⟫_ℂ)
    {B : Set H4} (hb : MeasurableSet B) :
    J.projection B = S.data.J.projection B :=
  (laws S.regular).canonical J h hb

end Symmetry

variable {Tag : Type} {r : Tag → ℕ} {D : ComponentData.Kernels r}
    {M : Model (TensorLabels.Space r)}

def ofModel (h : ComponentData.Represents D M) : Symmetry M.Space where
  U := M.poincare
  comp := by
    intro g k
    let R := h.realizes h.axioms
    rw [← R.action_eq,← R.action_eq,← R.action_eq]
    exact R.cyclic.comp R.conditions.covariant g k
  norm := fun g => M.data.M.unitary (M.element g)
  continuous := (h.realizes h.axioms).strong_poincare (TensorLabels.regular r)
  Ω := M.data.o.Ω
  unit := M.data.o.unit
  fixes := fun g => M.fields.fixes (M.element g)
  unique := by
    intro u hu
    simp only [M.poincare_move] at hu
    exact M.data.uniqueVacuum u hu
  spectrum := by
    intro v
    simp only [M.poincare_move]
    rw [M.data.zero_iff future_closed.isOpen_compl,M.data.positiveEnergy]
    rfl

theorem projection (h : ComponentData.Represents D M) {B : Set H4} (hb : MeasurableSet B) :
    M.data.J.projection B = (ofModel h).data.J.projection B := by
  refine (ofModel h).unique_spectral_measure M.data.J ?_ hb
  intro u x
  change _ = ⟪u,M.poincare (Frame.move x) u⟫_ℂ
  rw [M.poincare_move]
  exact M.data.spectralRepresentation u x

end OperatorTheory
end TensorWightman.QFT
