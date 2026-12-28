module

public import TensorWightman.Rayleigh

@[expose] public section

/-!
# The joint spectrum as support of the projection-valued measure

The support is characterized by vanishing on open sets. It has full
measure for every state, even in a nonseparable state space. The only
countability argument concerns the topology of four-momentum space.
-/

noncomputable section
open MeasureTheory Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate ENNReal

namespace TensorWightman.QFT.Last
open Profile

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

namespace Joint
variable (J : Joint E) {S : Set H4}

def support : Set H4 := {p | ∀ U : Set H4, IsOpen U → p ∈ U → J.projection U ≠ 0}

abbrev EmptyOpen := {U : Set H4 // IsOpen U ∧ J.projection U = 0}

lemma outside :
    J.supportᶜ = ⋃ U : J.EmptyOpen, U.val := by
  ext p
  rw [mem_iUnion]
  constructor
  · intro hp
    change ¬ ∀ U : Set H4, IsOpen U → p ∈ U → J.projection U ≠ 0 at hp
    push Not at hp
    obtain ⟨U,hU,hp,he⟩ := hp
    exact ⟨⟨U,hU,he⟩,hp⟩
  rintro ⟨U,hU⟩ h
  exact h _ U.property.1 hU U.property.2

lemma support_closed : IsClosed J.support := by
  rw [← isOpen_compl_iff,J.outside]
  exact isOpen_iUnion fun U => U.property.1

lemma null_vector (hs : MeasurableSet S) (v : E) :
    J.diagonal v S = 0 ↔ J.projection S v = 0 := by
  have ha := J.diagonalIdentity S hs v
  have hi : ⟪J.projection S v,J.projection S v⟫_ℂ = ⟪v,J.projection S v⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right,J.selfAdjoint S hs,
      ← ContinuousLinearMap.comp_apply,J.intersection S S hs hs,inter_self]
  rw [← hi] at ha
  constructor
  · intro hz
    exact (inner_self_eq_zero (𝕜 := ℂ)).mp (by simpa [hz] using! ha.symm)
  · intro hz
    rw [hz,inner_zero_right,Complex.ofReal_eq_zero] at ha
    exact (ENNReal.toReal_eq_zero_iff _).mp ha |>.resolve_right (measure_ne_top _ _)

lemma null_iff (hs : MeasurableSet S) :
    J.projection S = 0 ↔ ∀ v, J.diagonal v S = 0 := by
  simp_rw [J.null_vector hs]
  exact ⟨fun h v => by rw [h]; rfl,fun h => ContinuousLinearMap.ext h⟩

theorem ae_support (u : E) : ∀ᵐ p ∂J.diagonal u, p ∈ J.support := by
  change J.diagonal u J.supportᶜ = 0
  obtain ⟨D,hd,he⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun U : J.EmptyOpen => U.val) (fun U => U.property.1)
  rw [J.outside,← he,measure_biUnion_null_iff hd]
  exact fun U _ => (J.null_iff U.property.1.measurableSet).mp U.property.2 u

theorem support_iff (hs : IsOpen S) : J.projection S = 0 ↔ Disjoint S J.support := by
  rw [Set.disjoint_left]
  refine ⟨fun he p hp h => h S hs hp he,fun he => (J.null_iff hs.measurableSet).mpr ?_⟩
  intro u
  apply measure_mono_null (show S ⊆ J.supportᶜ from fun _ hp => he hp)
  exact J.ae_support u

theorem supported_iff (hc : IsClosed S) :
    J.projection Sᶜ = 0 ↔ J.support ⊆ S := by
  rw [J.support_iff hc.isOpen_compl,Set.disjoint_left]
  exact ⟨fun h p hp => by_contra (fun hn => h hn hp),fun h _ hq hp => hq (h hp)⟩

lemma supported_map (a : H4 →L[ℝ] H4) (U : E → E)
    (h : ∀ v, (J.diagonal v).map a = J.diagonal (U v)) {p : H4} (hp : p ∈ J.support) :
    a p ∈ J.support := by
  intro B hb hq he
  apply hp (a ⁻¹' B) (hb.preimage a.continuous) hq
  apply (J.null_iff (hb.preimage a.continuous).measurableSet).mpr
  intro v
  rw [← Measure.map_apply a.continuous.measurable hb.measurableSet,h]
  exact (J.null_iff hb.measurableSet).mp he _

end Joint

namespace Data
variable (d : Data E)

theorem support_future : d.J.support ⊆ futureSet :=
  (d.J.supported_iff future_closed).mp d.positiveEnergy

theorem support_covariant (a : Proper) {p : H4} (hp : p ∈ d.J.support) :
    dualAction a p ∈ d.J.support := by
  let g := d.M.coordinates.symm (a,0)
  have hg : (d.M.coordinates g).1 = a := congrArg Prod.fst (d.M.coordinates.apply_symm_apply _)
  rw [← hg]
  exact d.J.supported_map _ _ (d.diagonal_covariance g) hp

theorem vacuum_support : (0 : H4) ∈ d.J.support := by
  by_contra hn
  have hh := d.J.ae_support d.o.Ω
  have he : d.J.diagonal d.o.Ω {0} = 0 :=
    measure_mono_null (singleton_subset_iff.mpr (show (0 : H4) ∈ d.J.supportᶜ from hn)) hh
  rw [d.J.null_vector Cluster.origin,d.vacuum_projection,d.o.fix] at he
  exact (norm_ne_zero_iff.mp (d.o.unit ▸ one_ne_zero)) he

end Data
end TensorWightman.QFT.Last
