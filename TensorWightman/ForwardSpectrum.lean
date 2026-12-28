module

public import TensorWightman.ForwardDual
public import TensorWightman.FullBoundary

@[expose] public section

/-!
# Spectral support from polynomial growth at large heights

A different polynomial is allowed on each ray. The closed half-spaces
from these rays suffice on compact tests by a finite subcover argument.
-/

noncomputable section
open Set Function Filter Topology

namespace TensorWightman.QFT.Forward
open Profile Tube JointVacuum

variable {n : ℕ} {J : Set (Fin n)} {G : ComplexPoints n → ℂ}
    {y : RealPoints n} {T : Functional n}

/-- Polynomial growth on each ray separately at infinity. -/
def Far (J : Set (Fin n)) (G : ComplexPoints n → ℂ) : Prop :=
  ∀ y ∈ Directions J, FarBound G y

theorem support_of_halfspaces
    (h : ∀ y ∈ Directions J, Carriers.OnCompact (halfspace y) (relative T)) :
    Supported J T := by
  intro f hf hz
  let B (i : Directions J) := halfspace i.1
  have hc (i : Directions J) : IsClosed (B i) := halfspace_closed _
  have ho (i : Directions J) := (hc i).isOpen_compl
  have hu : tsupport ⇑f ⊆ ⋃ i : Directions J, (B i)ᶜ := by
    intro p hp
    by_contra e
    have hd : Dual J p := fun y hy => by
      by_contra hn
      exact e (mem_iUnion.mpr ⟨⟨y,hy⟩,hn⟩)
    exact (notMem_tsupport_iff_eventuallyEq.mpr (hz p (dual_iff.mp hd))) hp
  obtain ⟨s,hs⟩ := (show IsCompact (tsupport ⇑f) from hf).elim_finite_subcover _ ho hu
  apply Insertion.all_inter s hc (fun i => h i.1 i.2) f hf
  intro p hp
  apply notMem_tsupport_iff_eventuallyEq.mp
  intro e
  obtain ⟨i,hi,he⟩ := mem_iUnion₂.mp (hs e)
  exact he (hp i hi)

theorem Far.supported (h : Far J G) (hg : Regular J G)
    (ht : ∀ y ∈ Directions J, FullTrace G y T) : Supported J T :=
  support_of_halfspaces fun y hy => (h y hy).halfspace_support hg hy (ht y hy)

theorem Extension.supported (h : Extension J T G) (hf : Far J G) : Supported J T :=
  hf.supported h.regular (fun y hy f => h.boundary f y hy)

theorem Estimate.far {C : ℝ} {N : ℕ} (he : Estimate J T C N) (hC : 0 < C) :
    Far J (kernel J T) := by
  intro y hy
  obtain ⟨c,hc,hc',hm⟩ := margin_exists hy
  refine ⟨C * (1+‖y‖+c⁻¹)^N,N,N,by positivity,fun t ht x => ?_⟩
  have ht' := zero_le_one.trans ht
  have ha : Margin J c (imagPart (point x (t • y))) := by
    rw [imag_point]
    intro i hi
    rw [margin_smul ht']
    exact (le_mul_of_one_le_left hc.le ht).trans (mul_le_mul_of_nonneg_left (hm i hi) ht')
  apply (he c hc hc' _ ha).trans
  rw [mul_assoc C,mul_assoc C,← mul_pow,← mul_pow]
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply pow_le_pow_left₀ (by positivity)
  have hb := point_norm x (t • y)
  rw [norm_smul,Real.norm_of_nonneg ht'] at hb
  calc
    _ ≤ 1 + (‖x‖ + t * ‖y‖) + c⁻¹ := by gcongr
    _ ≤ t * (1 + ‖x‖ + ‖y‖ + c⁻¹) := by
      nlinarith [le_mul_of_one_le_left (norm_nonneg x) ht, le_mul_of_one_le_left (inv_nonneg.mpr hc.le) ht]
    _ ≤ _ := by
      rw [mul_assoc,mul_left_comm (1+‖y‖+c⁻¹)]
      apply mul_le_mul_of_nonneg_left _ ht'
      nlinarith [mul_nonneg (norm_nonneg y) (norm_nonneg x),
        mul_nonneg (inv_nonneg.mpr hc.le) (norm_nonneg x)]

theorem Supported.far (h : Supported J T) : Far J (kernel J T) := by
  obtain ⟨_,_,hc,he⟩ := h.growth
  exact he.far hc

theorem supported_iff :
    Supported J T ↔ ∃ G, Extension J T G ∧ Far J G :=
  ⟨fun h => ⟨_,h.extension,h.far⟩,fun ⟨_,h,hf⟩ => h.supported hf⟩

theorem HeightBound.reconstruct (hh : HeightBound J G)
    (hd : DifferentiableOn ℂ G (domain J)) (hf : Far J G) :
    ∃! T : Functional n, Supported J T ∧ BoundaryValue J G T ∧
      EqOn G (kernel J T) (domain J) := by
  obtain ⟨T,ht,hu⟩ := hh.tempered hd
  have hs := hf.supported (hh.regular hd) (fun _ hy => ht.ray hy)
  obtain ⟨y,hy⟩ := directions_nonempty J
  exact ⟨T,⟨hs,ht,hs.identify hd hy (fun f _ => ht.ray hy f)⟩,fun _ h => hu _ h.2.1⟩

end TensorWightman.QFT.Forward
