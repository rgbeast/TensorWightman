module

public import TensorWightman.AnalyticBoundary

@[expose] public section

/-!
# Weak recovery from convergent analytic samples

With the uniform short-ray estimates, the balanced samples also
determine the limiting tempered boundary. The hierarchy may be
truncated at any order. No positive extension is required.
-/

noncomputable section
open Set Function Filter Topology
open scoped Real

namespace TensorWightman.QFT.AnalyticData
open Profile Tube JointVacuum EuclideanStates
open Fields (Index)
open ComponentData (Kernels ZeroAbove SameThrough ProductBoundsThrough WeakLimitThrough
  WeakThrough Balanced)
open Forward (RealPoints Directions afterFirst pairing)
open Scalar.TimeFirst (Test transport)

variable {Tag I : Type} {r : Tag → ℕ} {S : I → Family r} {A : I → Kernels r}
    {D B : Kernels r} {V : Windows (Index r)} {L : Filter I} {d : ℕ}

lemma SampleLimits.identify (he : SampleLimits S L V (Balanced d))
    (h : ∀ a, RepresentsThrough (S a) (A a) d) (hb : ProductBoundsThrough A d)
    {u v : Ultrafilter I} (hu : ↑u ≤ L) (hv : ↑v ≤ L)
    (w : WeakLimitThrough A u D d) (w' : WeakLimitThrough A v B d) :
    SameThrough D B d := by
  have hx : EqualSamples (canonical D) (canonical B) V (Balanced d) := by
    intro s t hr
    obtain ⟨z,hz⟩ := he s t hr
    have hw := InteriorLimit.sample (interior_of_weak h hb w) (R := Balanced d)
      V (fun _ _ hi => hi.1) s t hr
    have hw' := InteriorLimit.sample (interior_of_weak h hb w') (R := Balanced d)
      V (fun _ _ hi => hi.1) s t hr
    exact (tendsto_nhds_unique hw (hz.mono_left hu)).trans
      (tendsto_nhds_unique (hz.mono_left hv) hw')
  intro n hn i
  exact RepresentsThrough.boundary_eq (canonical_limit h w) (canonical_limit h w')
    ((balanced_iff (RepresentsThrough.holomorphic (canonical_limit h w))
      (RepresentsThrough.holomorphic (canonical_limit h w')) V).mp hx) hn i

theorem SampleLimits.weak [L.NeBot] (he : SampleLimits S L V (Balanced d))
    (h : ∀ a, RepresentsThrough (S a) (A a) d) (hb : ProductBoundsThrough A d) :
    ∃! D : Kernels r, ZeroAbove D d ∧ WeakLimitThrough A L D d := by
  obtain ⟨v,hv⟩ := Ultrafilter.exists_le L
  obtain ⟨B,hz,w'⟩ := ProductBoundsThrough.ultralimit hb v
  have hw : WeakLimitThrough A L B d := by
    intro n hn i f
    apply (tendsto_iff_ultrafilter _ _ _).mpr
    intro u hu
    obtain ⟨D,_,w⟩ := ProductBoundsThrough.ultralimit hb u
    rw [← he.identify h hb hu hv w w' hn i]
    exact w hn i f
  exact ⟨B,⟨hz,hw⟩,fun D k => ZeroAbove.unique k.1 hz (WeakLimitThrough.unique k.2 hw)⟩

/-- A canonical way of storing both sequences of boundary values.
The convention above the cutoff does not assert the higher laws. -/
structure Recovery (S : I → Family r) (L : Filter I) (d : ℕ) where
  data : I → Kernels r
  limit : Kernels r
  represents : ∀ a, ZeroAbove (data a) d ∧ RepresentsThrough (S a) (data a) d
  zero : ZeroAbove limit d
  weak : WeakLimitThrough data L limit d

theorem Recovery.unique [L.NeBot] (x y : Recovery S L d) : x = y := by
  have ha : x.data = y.data := funext fun a => ZeroAbove.unique
    (x.represents a).1 (y.represents a).1
    (RepresentsThrough.unique (x.represents a).2 (y.represents a).2)
  have hb : (@Recovery.limit _ _ _ _ _ _ x) = (@Recovery.limit _ _ _ _ _ _ y) := by
    apply ZeroAbove.unique x.zero y.zero
    have hw : WeakLimitThrough y.data L x.limit d := ha ▸ x.weak
    intro n hn i
    exact WeakLimitThrough.unique hw y.weak hn i
  cases x
  cases y
  congr 1

theorem UniformThrough.recover [L.NeBot] (h : UniformThrough S d)
    (he : SampleLimits S L V (Balanced d)) :
    ∃! x : Recovery S L d, ProductBoundsThrough x.data d := by
  obtain ⟨A,⟨ha,hb⟩,_⟩ := UniformThrough.reconstruct h
  obtain ⟨D,⟨hz,w⟩,_⟩ := he.weak (fun a => (ha a).2) hb
  exact ⟨⟨A,D,ha,hz,w⟩,hb,fun x _ => x.unique _⟩

namespace Recovery

variable (x : Recovery S L d)

theorem interior (hb : ProductBoundsThrough x.data d) :
    InteriorLimit S L (canonical x.limit) d :=
  interior_of_weak (fun a => (x.represents a).2) hb x.weak

theorem represented [L.NeBot] : RepresentsThrough (canonical x.limit) x.limit d :=
  canonical_limit (fun a => (x.represents a).2) x.weak

theorem simultaneous (hb : ProductBoundsThrough x.data d)
    {n : ℕ} (hn : n ≤ d) (i : Fin n → Index r) {X : Type*} {M : Filter X}
    {u : X → I} (hu : Tendsto u M L)
    {y : X → RealPoints n} (hy : Tendsto y M (𝓝[Directions (afterFirst n)] 0))
    {g : X → Test n} {f : Test n} (hf : Tendsto g M (𝓝 f)) :
    Tendsto (fun b => pairing (S (u b) i) (g b) (y b)) M (𝓝 (x.limit i (transport n f))) :=
  AnalyticData.simultaneous (fun a => (x.represents a).2) hb x.weak hn i hu hy hf

end Recovery

theorem weak_recovery_iff {U : ℕ → Family r} (V : Windows (Index r)) :
    (UniformThrough U d ∧ SampleLimits U atTop V (Balanced d)) ↔
      Nonempty (Recovery U atTop d) := by
  constructor
  · rintro ⟨h,he⟩
    obtain ⟨x,_⟩ := (UniformThrough.recover h he).exists
    exact ⟨x⟩
  rintro ⟨x⟩
  have hb : ProductBoundsThrough x.data d := WeakThrough.bounds x.weak
  exact ⟨uniform_through_iff.mpr ⟨x.data,fun a => (x.represents a).2,hb⟩,
    SampleLimit.limits (InteriorLimit.sample (x.interior hb) V (fun _ _ hr => hr.1))⟩

end TensorWightman.QFT.AnalyticData
