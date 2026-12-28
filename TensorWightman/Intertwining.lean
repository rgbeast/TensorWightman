module

public import TensorWightman.Correspondence

@[expose] public section

/-!
# Uniqueness of the physical realization

The unitary respects all spacetime smearings, the vacuum, fields on
the cyclic polynomial domains, the Poincaré representation and the
joint spectral measure. It maps the graphs of time generators whenever
the two generators are specified by the strong derivative.
-/

noncomputable section
open Set Function Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.JointVacuum
open Profile Last Last.Bochner Wightman Reconstruction
open Corr (SpaceTest)

variable {L : Type} [AddCommGroup L] [Module ℂ L]
    {R : Labels L} {S : Distributions L} {M N : Model L}

namespace Model
variable (M) in
def element (g : Frame) := M.data.M.coordinates.symm (Frame.coordinates g)

variable (M) in
lemma frame_element (g : Frame) : M.frame (M.element g) = g := by
  simp only [frame,element,Equiv.apply_symm_apply,Equiv.symm_apply_apply]

variable (M) in
def poincare (g : Frame) := M.data.M.onStates (M.element g)

variable (M) in
lemma poincare_frame (g : M.data.M.G) : M.poincare (M.frame g) = M.data.M.onStates g := by
  simp only [poincare,frame,element,Equiv.apply_symm_apply,Equiv.symm_apply_apply]

variable (M) in
lemma poincare_move (x : H4) : M.poincare (Frame.move x) = M.data.M.shift x := by
  rw [← M.frame_move,M.poincare_frame]
  rfl

namespace Realizes
variable (h : M.Realizes S R) (k : N.Realizes S R)

lemma unitary_inverse : (h.unitary k).symm = k.unitary h :=
  h.cyclic.identify_inverse k.cyclic

theorem unitary_vacuum : h.unitary k M.data.o.Ω = N.data.o.Ω :=
  h.unitary_word k []

lemma unitary_core : MapsTo (h.unitary k) (M.fields.core : Set M.Space) N.fields.core :=
  h.cyclic.identify_mem k.cyclic

def coreEquiv : M.fields.core ≃ₗ[ℂ] N.fields.core where
  toLinearMap := h.cyclic.transport k.cyclic
  invFun := k.cyclic.transport h.cyclic
  left_inv u := by
    apply Subtype.ext
    change k.unitary h (h.unitary k u.val) = u.val
    rw [← h.unitary_inverse,LinearIsometryEquiv.symm_apply_apply]
  right_inv v := by
    apply Subtype.ext
    change h.unitary k (k.unitary h v.val) = v.val
    rw [← h.unitary_inverse,LinearIsometryEquiv.apply_symm_apply]

lemma coreEquiv_apply (u : M.fields.core) :
    (h.coreEquiv k u : N.Space) = h.unitary k u.val := rfl

lemma restricted (i : L) (f : SpaceTest) :
    h.cyclic.field i f = M.fields.restrictedAt i f := by
  apply h.cyclic.on_elements
  intro l
  rw [Cyclic.act]
  rfl

theorem unitary_field (i : L) (f : SpaceTest) (u : M.fields.core) :
    h.coreEquiv k (M.fields.restrictedAt i f u) =
      N.fields.restrictedAt i f (h.coreEquiv k u) := by
  rw [← h.restricted,← k.restricted]
  exact h.cyclic.intertwines_field k.cyclic i f u

include h in
lemma poincare_word (g : Frame) (p : Words L) :
    M.poincare g (M.ket p) = M.ket (R.act g p) := by
  rw [poincare,h.ket_covariance,M.frame_element]

lemma action_eq (g : Frame) : h.cyclic.action h.conditions.covariant g = M.poincare g := by
  apply ContinuousLinearMap.ext
  let a := h.cyclic.action h.conditions.covariant g
  refine h.cyclic.agrees (A := a.toLinearMap) (B := (M.poincare g).toLinearMap)
    a.continuous (M.poincare g).continuous ?_
  intro p
  exact (h.cyclic.action_apply h.conditions.covariant g p).trans (h.poincare_word g p).symm

theorem unitary_poincare (g : Frame) (u : M.Space) :
    h.unitary k (M.poincare g u) = N.poincare g (h.unitary k u) := by
  rw [← h.action_eq,← k.action_eq]
  exact h.cyclic.intertwines_motion k.cyclic h.conditions g u

theorem unitary_shift (x : H4) (u : M.Space) :
    h.unitary k (M.data.M.shift x u) = N.data.M.shift x (h.unitary k u) := by
  rw [← M.poincare_move,← N.poincare_move,h.unitary_poincare]

lemma translations_eq (x : H4) :
    (h.cyclic.data h.conditions).M.shift x = M.data.M.shift x :=
  (h.action_eq (Frame.move x)).trans (M.poincare_move x)

include h in
theorem strong_translations (u : M.Space) :
    Continuous (fun x => M.data.M.shift x u) := by
  simp_rw [← h.translations_eq]
  exact h.cyclic.strong_translation h.conditions u

lemma projections_eq {B : Set H4} (hB : MeasurableSet B) :
    (h.cyclic.data h.conditions).J.projection B = M.data.J.projection B := by
  symm
  apply (h.cyclic.tests h.conditions).unique_measure M.data.J _ hB
  intro u x
  change Last.charFun _ _ = ⟪u,(h.cyclic.data h.conditions).M.shift x u⟫_ℂ
  rw [h.translations_eq]
  exact M.data.spectralRepresentation u x

theorem unitary_projection {B : Set H4} (hB : MeasurableSet B) (u : M.Space) :
    h.unitary k (M.data.J.projection B u) = N.data.J.projection B (h.unitary k u) := by
  rw [← h.projections_eq hB,← k.projections_eq hB]
  exact h.cyclic.intertwines_projection k.cyclic h.conditions hB u

theorem unitary_measure (u : M.Space) :
    M.data.J.diagonal u = N.data.J.diagonal (h.unitary k u) := by
  apply wave_unique
  intro x
  rw [M.data.spectralRepresentation,N.data.spectralRepresentation]
  change ⟪u,M.data.M.shift x u⟫_ℂ =
    ⟪h.unitary k u,N.data.M.shift x (h.unitary k u)⟫_ℂ
  rw [← h.unitary_shift,(h.unitary k).inner_map_map]

lemma generator_eq (H : M.Space →ₗ.[ℂ] M.Space) :
    Generates (h.cyclic.data h.conditions) H ↔ Generates M.data H := by
  have he (u : M.Space) :
      (fun t : ℝ => (h.cyclic.data h.conditions).M.shift (Last.pos (t,0)) u) =
      (fun t : ℝ => M.data.M.shift (Last.pos (t,0)) u) := by
    funext t
    rw [h.translations_eq]
  unfold Generates
  refine forall_congr' fun u => forall_congr' fun v => ?_
  exact iff_congr Iff.rfl (iff_of_eq (congrArg (fun f : ℝ → M.Space =>
    HasDerivAt f (Complex.I • v) 0) (he u)))

theorem unitary_generator {H : M.Space →ₗ.[ℂ] M.Space} {K : N.Space →ₗ.[ℂ] N.Space}
    (hh : Generates M.data H) (hk : Generates N.data K) (u v : M.Space) :
    (u,v) ∈ H.graph ↔ (h.unitary k u,h.unitary k v) ∈ K.graph :=
  h.cyclic.intertwines_generator k.cyclic h.conditions
    ((h.generator_eq H).mpr hh) ((k.generator_eq K).mpr hk) u v

end Realizes
end Model
end TensorWightman.QFT.JointVacuum
