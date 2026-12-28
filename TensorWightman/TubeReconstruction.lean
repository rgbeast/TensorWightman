module

public import TensorWightman.SliceSpectrum
public import TensorWightman.ForwardComparison

@[expose] public section

/-!
# Reconstructing a family of tempered spectral distributions

At small heights just one common ray is required. On each ray at
infinity, the polynomial may depend both on the direction and on
the family member. The resulting full-tube estimates are uniform.
-/

noncomputable section
open Set Function Filter Topology MeasureTheory

namespace TensorWightman.QFT.Forward
open Profile Tube JointVacuum

variable {n : ℕ} {J : Set (Fin n)} {y : RealPoints n}
    {G H : ComplexPoints n → ℂ} {T : Functional n}
    {I : Type} {F : I → ComplexPoints n → ℂ} {A : I → Functional n}

lemma BoundaryValue.congr (h : BoundaryValue J G T) (he : EqOn G H (domain J)) :
    BoundaryValue J H T := by
  intro f
  apply (h f).congr'
  filter_upwards [self_mem_nhdsWithin] with v hv
  exact integral_congr_ae (ae_of_all _ fun x =>
    congrArg (fun z => z * f x) (he (point_mem x hv)))

lemma Far.congr (h : Far J G) (he : EqOn G H (domain J)) : Far J H := by
  intro v hv
  obtain ⟨C,N,M,hC,hb⟩ := h v hv
  refine ⟨C,N,M,hC,fun t ht x => ?_⟩
  rw [← he (point_mem x (directions_smul hv (zero_lt_one.trans_le ht)))]
  exact hb t ht x

/-- Agreement refers only to the open tube. -/
structure Represents (J : Set (Fin n)) (G : ComplexPoints n → ℂ) (T : Functional n) : Prop where
  supported : Supported J T
  boundary : BoundaryValue J G T
  agrees : EqOn G (kernel J T) (domain J)

theorem Represents.extension (h : Represents J G T) : Extension J T G :=
  h.supported.representative_iff.mpr h.agrees

theorem Represents.far (h : Represents J G T) : Far J G :=
  h.supported.far.congr h.agrees.symm

theorem represents_iff (hy : y ∈ Directions J) :
    Represents J G T ↔ Regular J G ∧ Far J G ∧ FullTrace G y T := by
  refine ⟨fun h => ⟨h.extension.regular,h.far,h.boundary.ray hy⟩,fun ⟨hg,hf,ht⟩ => ?_⟩
  have hs := hf.spectral hg hy ht
  have he := hs.identify hg.holomorphic hy (fun f _ => ht f)
  exact ⟨hs,hs.full_boundary.congr he.symm,he⟩

/-- The only uniform assumption is the polynomial bound on a single
short ray. No boundary distribution is supplied. -/
structure RayData (J : Set (Fin n)) (F : I → ComplexPoints n → ℂ) (y : RealPoints n) : Prop where
  regular : ∀ i, Regular J (F i)
  far : ∀ i, Far J (F i)
  bound : RayBound F y

theorem RayData.reconstruct (h : RayData J F y) (hy : y ∈ Directions J) :
    ∃! A : I → Functional n, (∀ i, Represents J (F i) (A i)) ∧
      ∀ f, Schwartz.BoundedAt A f := by
  choose A hA using fun i => (h.bound.tempered h.regular hy i).exists
  have ha (i) := (represents_iff hy).mpr ⟨h.regular i,h.far i,hA i⟩
  exact ⟨A,⟨ha,h.bound.boundaries (fun i => (ha i).extension) hy⟩,fun _ e =>
    funext fun i => ((e.1 i).boundary.ray hy).unique (hA i)⟩

theorem Represents.ray_data (ha : ∀ i, Represents J (F i) (A i))
    (hb : ∀ f, Schwartz.BoundedAt A f) (hy : y ∈ Directions J) : RayData J F y := by
  obtain ⟨C,N,hC,he⟩ := family_growth (fun i => (ha i).supported) hb
  obtain ⟨B,M,K,hB,hh⟩ := ray_of_estimate hC he hy
  refine ⟨fun i => (ha i).extension.regular,fun i => (ha i).far,B,M,K,hB,fun i t ht hu x => ?_⟩
  rw [(ha i).agrees (point_mem x (directions_smul hy ht))]
  exact hh i t ht hu x

theorem ray_data_iff (hy : y ∈ Directions J) : RayData J F y ↔
    ∃ A : I → Functional n, (∀ i, Represents J (F i) (A i)) ∧
      ∀ f, Schwartz.BoundedAt A f :=
  ⟨fun h => (h.reconstruct hy).exists,
    fun ⟨_,ha,hb⟩ => Represents.ray_data ha hb hy⟩

theorem RayData.estimate (h : RayData J F y) (hy : y ∈ Directions J) :
    ∃ C : ℝ, ∃ N : ℕ, 0 < C ∧ ∀ i, ∀ c : ℝ, 0 < c → c ≤ 1 →
      ∀ z : ComplexPoints n, Margin J c (imagPart z) →
        ‖F i z‖ ≤ C * (1 + ‖z‖ + c⁻¹)^N := by
  obtain ⟨_,⟨ha,hb⟩,_⟩ := h.reconstruct hy
  obtain ⟨C,N,hC,he⟩ := family_growth (fun i => (ha i).supported) hb
  refine ⟨C,N,hC,fun i c hc hu z hz => ?_⟩
  rw [(ha i).agrees (show z ∈ domain J from fun j hj => hc.trans_le (hz j hj))]
  exact he i c hc hu z hz

end TensorWightman.QFT.Forward
