module

public import TensorWightman.SpectralCovariance
public import TensorWightman.SpectralTests
public import TensorWightman.ReehSchlieder
public import TensorWightman.ConnectedSpectrum

/-!
# A common local smearing sees the whole one-field spectral measure class

Apply the library's convolution argument after a measurable spectral
projection. The result concerns the orbit of each field acting on the
vacuum. It makes no assertion that this one-field subspace is cyclic.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology MeasureTheory
open scoped Real InnerProductSpace ComplexConjugate
open TensorWightman TensorWightman.QFT
open TensorWightman.QFT.Corr (SpaceTest)
open TensorWightman.QFT.Last TensorWightman.QFT.Reconstruction

namespace TensorWightman.QFT.OneFieldSpectrum
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {d : Last.Data E} {B U : Set H4} {f : SpaceTest}
  {A : SpaceTest →L[ℂ] E}

def Translates (d : Last.Data E) (A : SpaceTest →L[ℂ] E) : Prop :=
  ∀ x g, A (shiftTest x g) = d.M.shift x (A g)

theorem commute (d : Last.Data E) (hb : MeasurableSet B) (x : H4) (u : E) :
    d.J.projection B (d.M.shift x u) = d.M.shift x (d.J.projection B u) := by
  let g := d.M.pureTranslation x
  have he (p : H4) : dualAction (d.M.coordinates g).1 p = p := by
    apply ext_inner_right ℝ
    intro y
    have h := dual_inner (d.M.coordinates g).1 p y
    have hi : (d.M.coordinates g).1.val.val y = y := by
      rw [(d.M.translationCoordinates x).1]
      rfl
    rwa [hi] at h
  have ht : dualAction (d.M.coordinates g).1 ⁻¹' B = B := by
    ext p
    rw [mem_preimage,he]
  exact (d.projection_covariance g hb u).trans (by rw [ht]; rfl)

theorem Translates.project (ha : Translates d A) (hb : MeasurableSet B) :
    Translates d ((d.J.projection B).comp A) := by
  intro x g
  simp only [ContinuousLinearMap.comp_apply,ha x g,commute d hb]

theorem Translates.null_iff (ha : Translates d A) (hf : Reeh.WaveTest U f)
    (hb : MeasurableSet B) :
    d.J.projection B (A f) = 0 ↔ ∀ g, d.J.projection B (A g) = 0 := by
  refine ⟨fun h g => ?_,fun h => h f⟩
  let F := (d.J.projection B).comp A
  exact hf.convolution_zero F (M := d.M) (μ := d.J.diagonal (F g))
    (d.spectralRepresentation _) h
    (fun x _ => ha.project hb x f) (fun x _ => ha.project hb x g)

theorem Translates.diagonal (ha : Translates d A) (hf : Reeh.WaveTest U f)
    (hb : MeasurableSet B) :
    d.J.diagonal (A f) B = 0 ↔ ∀ g, d.J.diagonal (A g) B = 0 := by
  simp only [Wightman.FieldsOn.null_projection d hb]
  exact ha.null_iff hf hb

theorem Translates.dominates (ha : Translates d A) (hf : Reeh.WaveTest U f)
    (g : SpaceTest) : d.J.diagonal (A g) ≪ d.J.diagonal (A f) :=
  Measure.AbsolutelyContinuous.mk fun _ hb hz => (ha.diagonal hf hb).mp hz g

theorem Translates.center (ha : Translates d A) :
    Translates d (d.o.Q.comp A) := by
  intro x g
  have he := commute d (measurableSet_singleton (0:H4)) x (A g)
  rw [d.vacuum_projection] at he
  change A (shiftTest x g) - d.o.P (A (shiftTest x g)) =
    d.M.shift x (A g - d.o.P (A g))
  rw [ha x g,he,map_sub]

theorem centered_below {b : ℝ} (he : d.J.projection (energyBand b) = 0) (u : E) :
    d.J.projection (below b) (d.o.Q u) = 0 :=
  (d.zero_iff (below_open b) _).mp (d.connected_below he u)

/-- A single wave test is cyclic for the subspace of all smearings of
one field on the vacuum, with translations as the generating action. -/
theorem Translates.orbit (ha : Translates d A) (hf : Reeh.WaveTest U f)
    (g : SpaceTest) :
    A g ∈ (Submodule.span ℂ (range (fun x => d.M.shift x (A f)))).topologicalClosure := by
  let Z := Submodule.span ℂ (range (fun x => d.M.shift x (A f)))
  let K := Z.topologicalClosure
  have hK : IsClosed (K : Set E) := Z.isClosed_topologicalClosure
  let : CompleteSpace K := hK.completeSpace_coe
  have hm (x : H4) : d.M.shift x (A f) ∈ K :=
    Z.le_topologicalClosure (Submodule.subset_span ⟨x,rfl⟩)
  have hi (x : H4) : K ≤ K.comap (d.M.shift x).toLinearMap := by
    apply Z.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      rintro _ ⟨y,rfl⟩
      change d.M.shift x (d.M.shift y (A f)) ∈ K
      rw [← d.M.shift_add]
      exact hm _
    · exact hK.preimage (d.M.shift x).continuous
  let u := A g - K.starProjection (A g)
  have hu : u ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal (A g)
  have hz (z : E) (h : z ∈ K) : ⟪u,z⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal' K u).mp hu z h
  let D := (innerSL ℂ u).comp A
  have he (k : SpaceTest) : D k = ⟪u,A k⟫_ℂ := rfl
  have hzero : u = 0 := by
    apply hf.detect (M := d.M) (μ := d.J.diagonal u) (d.spectralRepresentation _)
    calc
      _ = D (Cluster.convolution f g) := by
        rw [Cluster.convolution_apply]
        apply integral_congr_ae
        filter_upwards with x
        rw [he,ha x g]
        have hw := hz _ (show d.M.shift x (K.starProjection (A g)) ∈ K from
          hi x (K.starProjection_apply_mem (A g)))
        have ht : d.M.shift x u = d.M.shift x (A g) - d.M.shift x (K.starProjection (A g)) :=
          map_sub _ _ _
        rw [ht,inner_sub_right,hw,sub_zero]
      _ = 0 := by
        rw [Cluster.convolution_swap,Cluster.convolution_apply]
        apply integral_eq_zero_of_ae
        filter_upwards with x
        rw [he,ha x f,hz _ (hm x),mul_zero]
        rfl
  exact Submodule.starProjection_eq_self_iff.mp (sub_eq_zero.mp hzero).symm

end TensorWightman.QFT.OneFieldSpectrum
