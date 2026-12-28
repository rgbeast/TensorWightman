module

public import TensorWightman.AnalyticRecovery

@[expose] public section

/-!
# Comparison with a specified analytic target

When spectral representatives are known, the only extra bounds
are uniform on one short ray per tuple. They need hold only up to
the order being compared.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real

namespace TensorWightman.QFT.AnalyticData
open Profile Tube JointVacuum EuclideanStates
open Fields (Index)
open ComponentData (Kernels ProductBoundsThrough WeakLimitThrough WeakThrough Balanced)
open Forward (afterFirst Directions RealPoints pairing)
open Scalar.TimeFirst (Test transport)

variable {Tag I : Type} {r : Tag → ℕ} {S : I → Family r} {A : I → Kernels r}
    {F : Family r} {D : Kernels r} {L : Filter I} {V : Windows (Index r)} {d : ℕ}

def ShortRays (S : I → Family r) (d : ℕ) : Prop :=
  ∀ {n : ℕ}, n ≤ d → ∀ i : Fin n → Index r, ∃ y ∈ Directions (afterFirst n),
    Forward.RayBound (fun a => S a i) y

theorem short_rays_iff (ha : ∀ a, RepresentsThrough (S a) (A a) d) :
    ShortRays S d ↔ ProductBoundsThrough A d := by
  constructor
  · intro h n hn i f
    obtain ⟨y,hy,hb⟩ := h hn i
    exact hb.boundaries (fun a => (ha a hn i).extension) hy (product f)
  intro hb n hn i
  obtain ⟨y,hy,he⟩ := (uniform_through_iff.mpr ⟨A,ha,hb⟩) hn i
  exact ⟨y,hy,he.bound⟩

theorem SampleLimit.weak [L.NeBot] (he : SampleLimit S L F V (Balanced d))
    (ha : ∀ a, RepresentsThrough (S a) (A a) d)
    (hr : ShortRays S d) (h : RepresentsThrough F D d) : WeakLimitThrough A L D d := by
  have hb : ProductBoundsThrough A d := (short_rays_iff ha).mp hr
  obtain ⟨B,⟨_,w⟩,_⟩ := he.limits.weak ha hb
  have hx : EqualSamples (canonical B) F V (Balanced d) :=
    fun s t hst => tendsto_nhds_unique
      (InteriorLimit.sample (interior_of_weak ha hb w) (R := Balanced d)
        V (fun _ _ hi => hi.1) s t hst) (he s t hst)
  have hk : RepresentsThrough (canonical B) B d := canonical_limit ha w
  intro n hn i f
  rw [← RepresentsThrough.boundary_eq hk h
    ((balanced_iff (RepresentsThrough.holomorphic hk) (RepresentsThrough.holomorphic h) V).mp hx) hn i]
  exact w hn i f

theorem SampleLimit.simultaneous [L.NeBot] (he : SampleLimit S L F V (Balanced d))
    (ha : ∀ a, RepresentsThrough (S a) (A a) d)
    (hr : ShortRays S d) (h : RepresentsThrough F D d)
    {n : ℕ} (hn : n ≤ d) (i : Fin n → Index r) {X : Type*} {M : Filter X}
    {u : X → I} (hu : Tendsto u M L)
    {y : X → RealPoints n} (hy : Tendsto y M (𝓝[Directions (afterFirst n)] 0))
    {g : X → Test n} {f : Test n} (hf : Tendsto g M (𝓝 f)) :
    Tendsto (fun b => pairing (S (u b) i) (g b) (y b)) M (𝓝 (D i (transport n f))) :=
  AnalyticData.simultaneous ha ((short_rays_iff ha).mp hr) (he.weak ha hr h) hn i hu hy hf

theorem weak_target_iff {U : ℕ → Family r} {B : ℕ → Kernels r}
    (ha : ∀ a, RepresentsThrough (U a) (B a) d) (h : RepresentsThrough F D d)
    (V : Windows (Index r)) : WeakThrough B D d ↔
      ShortRays U d ∧ SampleLimit U atTop F V (Balanced d) := by
  refine ⟨fun w => ?_,fun k => k.2.weak ha k.1 h⟩
  have hb : ProductBoundsThrough B d := WeakThrough.bounds w
  have ht : InteriorLimit U atTop F d :=
    fun hn i => (interior_of_weak ha hb w hn i).congr_right (h hn i).agrees.symm
  exact ⟨(short_rays_iff ha).mpr hb,InteriorLimit.sample ht V (fun _ _ he => he.1)⟩

end TensorWightman.QFT.AnalyticData
