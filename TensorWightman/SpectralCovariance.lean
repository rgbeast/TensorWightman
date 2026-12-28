module

public import TensorWightman.Cluster

@[expose] public section

/-!
# Lorentz covariance of the energy-momentum projections

In the time-last dual variables the momentum action is the inverse
transpose of the spacetime action. The diagonal law is determined by
translation coefficients. Polarization then recovers all projections.
No extra covariance axiom for the joint resolution is needed.
-/

noncomputable section
open MeasureTheory Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.Last
open Profile

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def dualAction (a : Proper) : H4 →L[ℝ] H4 :=
  mom.symm.toContinuousLinearMap.comp ((lorentz a).toCLM.comp mom.toContinuousLinearMap)

lemma dual_momentum (a : Proper) (p : H4) : mom (dualAction a p) = (lorentz a).toCLM (mom p) :=
  mom.apply_symm_apply _

lemma dual_square (a : Proper) (p : H4) : square (dualAction a p) = square p := by
  rw [square_mom,square_mom,dual_momentum,(lorentz a).metric]

lemma dual_future (a : Proper) (p : H4) :
    dualAction a p ∈ futureSet ↔ p ∈ futureSet := by
  rw [← mom_future,dual_momentum,(lorentz a).cone,mom_future]

lemma dual_inner (a : Proper) (p x : H4) :
    ⟪dualAction a p,a.val.val x⟫_ℝ = ⟪p,x⟫_ℝ := by
  obtain ⟨q,rfl⟩ := pos.surjective x
  have he : a.val.val (pos q) = pos ((lorentz a).toCLM q) :=
    (pos.apply_symm_apply _).symm
  rw [he,pairing,pairing,dual_momentum,(lorentz a).metric]

namespace Motion
variable (M : Motion E)

lemma shift_covariance (g : M.G) (x : H4) (u : E) :
    M.shift ((M.coordinates g).1.val.val x) (M.onStates g u) =
      M.onStates g (M.shift x u) := by
  have he : M.pureTranslation ((M.coordinates g).1.val.val x) * g =
      g * M.pureTranslation x := by
    apply M.coordinates.injective
    apply Prod.ext
    · apply Subtype.ext
      rw [(M.productCoordinates _ _).1,(M.productCoordinates _ _).1,
        (M.translationCoordinates _).1,(M.translationCoordinates _).1,one_mul,mul_one]
    · rw [(M.productCoordinates _ _).2,(M.productCoordinates _ _).2,
        (M.translationCoordinates _).1,(M.translationCoordinates _).2,
        (M.translationCoordinates _).2,add_comm]
      rfl
  rw [shift,shift,← ContinuousLinearMap.comp_apply,← M.composition,he,M.composition]
  rfl

lemma onto (g : M.G) : Surjective (M.onStates g) := by
  let a := (M.coordinates g).1
  let t := (M.coordinates g).2
  let b := Reconstruction.Frame.invLin a
  obtain ⟨k,hk⟩ := M.coordinates.surjective (b,-b.val.val t)
  have he : g * k = M.pureTranslation 0 := by
    apply M.coordinates.injective
    apply Prod.ext
    · apply Subtype.ext
      rw [(M.productCoordinates _ _).1,(M.translationCoordinates _).1,hk]
      exact mul_inv_cancel a.val
    · rw [(M.productCoordinates _ _).2,(M.translationCoordinates _).2,hk]
      change a.val.val (-(a.val⁻¹).val t) + t = 0
      rw [map_neg,Reconstruction.Frame.undo,neg_add_cancel]
  intro u
  refine ⟨M.onStates k u,?_⟩
  rw [← ContinuousLinearMap.comp_apply,← M.composition,he]
  exact M.shift_zero u

end Motion

variable [CompleteSpace E]

/-- Scalar energy-momentum measures transform by pushforward. -/
theorem Joint.covariance (J : Joint E) {M : Motion E}
    (h : ∀ u, Law M u (J.diagonal u)) (g : M.G) (u : E) :
    (J.diagonal u).map (dualAction (M.coordinates g).1) =
      J.diagonal (M.onStates g u) := by
  let a := (M.coordinates g).1
  apply wave_unique
  intro x
  obtain ⟨y,rfl⟩ : ∃ y, a.val.val y = x := ⟨_,Reconstruction.Frame.undo a x⟩
  have he : charFun ((J.diagonal u).map (dualAction a)) (a.val.val y) =
      charFun (J.diagonal u) y := by
    change ∫ p, wave (a.val.val y) p ∂((J.diagonal u).map (dualAction a)) = _
    rw [integral_map (dualAction a).continuous.measurable.aemeasurable
      (wave_fixed _).aestronglyMeasurable]
    simp only [wave,dual_inner,charFun]
  rw [he,h,h]
  change ⟪u,M.shift y u⟫_ℂ =
    ⟪M.onStates g u,M.shift (a.val.val y) (M.onStates g u)⟫_ℂ
  rw [M.shift_covariance]
  exact (M.action.inner g u (M.shift y u)).symm

namespace Data
variable (d : Data E)

/-- Scalar energy-momentum measures transform by pushforward. -/
theorem diagonal_covariance (g : d.M.G) (u : E) :
    (d.J.diagonal u).map (dualAction (d.M.coordinates g).1) =
      d.J.diagonal (d.M.onStates g u) :=
  d.J.covariance (M := d.M) d.spectralRepresentation g u

/-- Covariance of the joint PVM at every measurable set. -/
theorem projection_covariance (g : d.M.G) {B : Set H4} (hb : MeasurableSet B) (u : E) :
    d.J.projection B (d.M.onStates g u) =
      d.M.onStates g (d.J.projection (dualAction (d.M.coordinates g).1 ⁻¹' B) u) := by
  let U := d.M.onStates g
  let A := dualAction (d.M.coordinates g).1
  let P := d.J.projection B
  let Q := d.J.projection (A ⁻¹' B)
  have hd (v : E) : ⟪U v,P (U v)⟫_ℂ = ⟪v,Q v⟫_ℂ := by
    rw [← d.J.diagonalIdentity _ hb,← d.J.diagonalIdentity _ (A.continuous.measurable hb)]
    change ((d.J.diagonal (d.M.onStates g v) B).toReal : ℂ) = _
    rw [← d.diagonal_covariance,Measure.map_apply A.continuous.measurable hb]
  have he : ((ContinuousLinearMap.adjoint U).comp (P.comp U)).toLinearMap = Q.toLinearMap := by
    apply (ext_inner_map _ _).mp
    intro v
    change ⟪(ContinuousLinearMap.adjoint U) (P (U v)),v⟫_ℂ = ⟪Q v,v⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_left]
    simpa only [inner_conj_symm] using! congrArg (starRingEnd ℂ) (hd v)
  apply ext_inner_right ℂ
  intro w
  obtain ⟨v,rfl⟩ := d.M.onto g w
  have ha : (ContinuousLinearMap.adjoint U) (P (U u)) = Q u := LinearMap.congr_fun he u
  change ⟪P (U u),U v⟫_ℂ = ⟪U (Q u),U v⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_left,ha]
  exact (d.M.action.inner g (Q u) v).symm

theorem invariant_projection (g : d.M.G) {B : Set H4} (hb : MeasurableSet B)
    (h : ∀ a p, dualAction a p ∈ B ↔ p ∈ B) (u : E) :
    d.J.projection B (d.M.onStates g u) = d.M.onStates g (d.J.projection B u) := by
  rw [d.projection_covariance g hb,show dualAction (d.M.coordinates g).1 ⁻¹' B = B
    from Set.ext (h _)]

theorem mass_squared_projection (g : d.M.G) {B : Set ℝ} (hb : MeasurableSet B) (u : E) :
    d.J.projection (square ⁻¹' B) (d.M.onStates g u) =
      d.M.onStates g (d.J.projection (square ⁻¹' B) u) := by
  have hc : Continuous square :=
    ((show Continuous (fun x : H4 => x 3) by fun_prop).pow 2).sub
      (Cluster.spaceMap.continuous.norm.pow 2)
  apply d.invariant_projection g (hc.measurable hb) _ u
  intro a p
  simp only [mem_preimage,dual_square]

def laws : ScalarLaws d.M := ⟨d.J.diagonal,d.J.finite,d.spectralRepresentation⟩

lemma projection_cut {B : Set H4} (hb : MeasurableSet B) (u : E) :
    d.J.projection B u = (d.laws.law u).cut hb := by
  rw [d.laws.canonical d.J d.spectralRepresentation hb]
  exact d.laws.P_apply hb u

/-- The atom at joint momentum zero is exactly the vacuum line. -/
theorem vacuum_projection : d.J.projection {0} = d.o.P := by
  apply ContinuousLinearMap.ext
  intro u
  rw [d.projection_cut Cluster.origin]
  exact Cluster.vacuum_cut (d.laws.law u) d.o d.vacuumInvariant d.uniqueVacuum

end Data
end TensorWightman.QFT.Last
