module

public import TensorWightman.AnalyticConvergence
public import TensorWightman.TubeCriteria

@[expose] public section

/-!
# Controlling the spectral boundary of a finite analytic family

Use a single common short-ray estimate for each label tuple.
The horizontal estimates away from the boundary and the far-ray
estimates need only hold individually. No boundary data, covariance
or positivity are part of the input.
-/

noncomputable section
open MeasureTheory Set Function Filter Topology
open scoped Real

namespace TensorWightman.QFT.AnalyticData
open Profile Tube JointVacuum EuclideanStates
open Fields (Index)
open ComponentData (Kernels ZeroAbove SameThrough ProductBoundsThrough WeakLimitThrough)
open Forward (Directions RealPoints ComplexPoints afterFirst domain pairing)
open Scalar.TimeFirst (Test transport)

variable {Tag I : Type} {r : Tag → ℕ} {S : I → Family r} {F G : Family r}
    {A : I → Kernels r} {D B : Kernels r} {L : Filter I} {d n : ℕ}

def RepresentsThrough (F : Family r) (D : Kernels r) (d : ℕ) : Prop :=
  ∀ {n : ℕ}, n ≤ d → ∀ i : Fin n → Index r, Forward.Represents (afterFirst n) (F i) (D i)

def UniformThrough (S : I → Family r) (d : ℕ) : Prop :=
  ∀ {n : ℕ}, n ≤ d → ∀ i : Fin n → Index r, ∃ y ∈ Directions (afterFirst n),
    Forward.RayData (afterFirst n) (fun a => S a i) y

theorem RepresentsThrough.unique (h : RepresentsThrough F D d) (k : RepresentsThrough F B d) :
    SameThrough D B d :=
  fun hn i => (h hn i).boundary.unique (k hn i).boundary

theorem RepresentsThrough.holomorphic (h : RepresentsThrough F D d) :
    HolomorphicThrough F d :=
  fun hn i => (h hn i).extension.holomorphic

theorem RepresentsThrough.boundary_eq (h : RepresentsThrough F D d)
    (k : RepresentsThrough G B d) (he : AgreeThrough F G d) : SameThrough D B d :=
  fun hn i => (h hn i).extension.boundary_unique (k hn i).extension (he hn i)

theorem UniformThrough.reconstruct (h : UniformThrough S d) :
    ∃! A : I → Kernels r, (∀ a, ZeroAbove (A a) d ∧ RepresentsThrough (S a) (A a) d) ∧
      ProductBoundsThrough A d := by
  have e (a : I) : ∃ D : Kernels r, ZeroAbove D d ∧ RepresentsThrough (S a) D d := by
    apply (regular_through (F := S a) (d := d) ?_).exists
    intro n hn i
    obtain ⟨y,hy,he⟩ := h hn i
    obtain ⟨C,N,M,hC,hb⟩ := he.bound
    exact ⟨y,hy,fun _ => he.regular a,fun _ => he.far a,C,N,M,hC,fun _ => hb a⟩
  choose A ha using e
  have hb : ProductBoundsThrough A d := by
    intro n hn i f
    obtain ⟨y,hy,he⟩ := h hn i
    exact he.bound.boundaries (fun a => ((ha a).2 hn i).extension) hy (product f)
  exact ⟨A,⟨ha,hb⟩,fun _ k => funext fun a => ZeroAbove.unique (k.1 a).1 (ha a).1
    (RepresentsThrough.unique (k.1 a).2 (ha a).2)⟩

theorem uniform_through_iff :
    UniformThrough S d ↔ ∃ A : I → Kernels r,
      (∀ a, RepresentsThrough (S a) (A a) d) ∧ ProductBoundsThrough A d := by
  constructor
  · intro h
    obtain ⟨A,⟨ha,hb⟩,_⟩ := UniformThrough.reconstruct h
    exact ⟨A,fun a => (ha a).2,hb⟩
  rintro ⟨A,h,hb⟩ n hn i
  obtain ⟨y,hy⟩ := Forward.directions_nonempty (afterFirst n)
  exact ⟨y,hy,Forward.Represents.ray_data (fun a => h a hn i)
    (product_bound _ (hb hn i)) hy⟩

theorem interior_of_weak (h : ∀ a, RepresentsThrough (S a) (A a) d)
    (hb : ProductBoundsThrough A d) (w : WeakLimitThrough A L D d) :
    InteriorLimit S L (canonical D) d :=
  fun hn i => (Forward.locally_uniform _ (hb hn i) (w hn i)).congr
    (fun a => (h a hn i).agrees.symm)

theorem canonical_limit [L.NeBot] (h : ∀ a, RepresentsThrough (S a) (A a) d)
    (w : WeakLimitThrough A L D d) : RepresentsThrough (canonical D) D d := by
  intro n hn i
  have hs := Forward.Supported.of_limit (Eventually.of_forall fun a => (h a hn i).supported) (w hn i)
  exact ⟨hs,hs.full_boundary,fun {_} _ => rfl⟩

theorem simultaneous (h : ∀ a, RepresentsThrough (S a) (A a) d)
    (hb : ProductBoundsThrough A d) (w : WeakLimitThrough A L D d)
    (hn : n ≤ d) (i : Fin n → Index r) {X : Type*} {M : Filter X}
    {u : X → I} (hu : Tendsto u M L)
    {y : X → RealPoints n} (hy : Tendsto y M (𝓝[Directions (afterFirst n)] 0))
    {g : X → Test n} {f : Test n} (hf : Tendsto g M (𝓝 f)) :
    Tendsto (fun x => pairing (S (u x) i) (g x) (y x)) M (𝓝 (D i (transport n f))) := by
  have ht := Forward.simultaneous (fun a => (h a hn i).supported) (hb hn i) (w hn i) hu hy hf
  apply ht.congr'
  filter_upwards [hy.eventually self_mem_nhdsWithin] with x hx
  exact integral_congr_ae (ae_of_all _ fun z =>
    congrArg (fun v => v * g x z) ((h (u x) hn i).agrees (Forward.point_mem z hx)).symm)

end TensorWightman.QFT.AnalyticData
