module

public import TensorWightman.UniformBoundary
public import TensorWightman.TubeConvergence

@[expose] public section

/-!
# Growth and convergence criteria through a fixed order

A bound along just one approach ray per component is equivalent to
the product bounds, and hence to uniform estimates on the full tubes.
The simultaneous limit lets tests vary while the imaginary parts
approach the edge and the distributions approach their weak limit.
-/

noncomputable section
open Set Function Filter Topology
open scoped Real

namespace TensorWightman.QFT
open Profile Tube JointVacuum
open Corr (SpaceTest)
open Fields (Index)
open EuclideanStates
open Scalar.TimeFirst (transport Test)
open Forward (RealPoints afterFirst Directions)

namespace Forward

variable {n : ℕ} {J : Set (Fin n)} {I : Type} {A : I → Functional n}
    {T : Functional n} {L : Filter I}

theorem estimate_iff (ha : ∀ i, Supported J (A i)) :
    (∃ C : ℝ, ∃ N : ℕ, 0 < C ∧ ∀ i, Estimate J (A i) C N) ↔
      ∀ f, Schwartz.BoundedAt A f := by
  obtain ⟨y,hy⟩ := directions_nonempty J
  exact ⟨fun ⟨_,_,hC,he⟩ => (ray_of_estimate hC he hy).boundaries (fun i => (ha i).extension) hy,
    family_growth ha⟩

theorem ray_iff (ha : ∀ i, Supported J (A i)) {y : RealPoints n} (hy : y ∈ Directions J) :
    RayBound (fun i => kernel J (A i)) y ↔ ∀ f, Schwartz.BoundedAt A f := by
  refine ⟨fun h => h.boundaries (fun i => (ha i).extension) hy,fun hb => ?_⟩
  obtain ⟨C,N,hC,he⟩ := family_growth ha hb
  exact ray_of_estimate hC he hy

theorem simultaneous (ha : ∀ i, Supported J (A i))
    (hb : ∀ g : Fin n → SpaceTest, Schwartz.BoundedAt A (product g))
    (hd : ∀ f, Tendsto (fun i => A i f) L (𝓝 (T f)))
    {X : Type*} {M : Filter X} {u : X → I} (hu : Tendsto u M L)
    {y : X → RealPoints n} (hy : Tendsto y M (𝓝[Directions J] 0))
    {g : X → Test n} {f : Test n} (hf : Tendsto g M (𝓝 f)) :
    Tendsto (fun x => pairing (kernel J (A (u x))) (g x) (y x)) M (𝓝 (T (transport n f))) := by
  obtain ⟨C,N,hC,he⟩ := family_growth ha (product_bound _ hb)
  exact (family_height he hC).simultaneous (fun i => (ha i).extension.regular)
    (fun i => (ha i).full_boundary) hd hu hy hf

end Forward

namespace ComponentData

variable {I : Type} {Tag : Type} {r : Tag → ℕ} {A : I → Kernels r}
    {D : Kernels r} {S : ℕ → Kernels r} {d n : ℕ} {V : Windows (Index r)}

def RayBoundsThrough (A : I → Kernels r) (d : ℕ) : Prop :=
  ∀ {n : ℕ}, n ≤ d → ∀ i : Fin n → Index r, ∃ y ∈ Directions (afterFirst n),
    Forward.RayBound (fun k => tubeValue (A k) i) y

theorem TubeBoundsThrough.products (h : TubeBoundsThrough A d)
    (ha : ∀ k, Kinematics (A k)) : ProductBoundsThrough A d := by
  intro n hn i f
  exact (Forward.estimate_iff (fun k => Forward.conserved_support ((ha k).spectrum i))).mp
    (h hn i) (product f)

theorem tube_bounds_iff (ha : ∀ k, Kinematics (A k)) :
    TubeBoundsThrough A d ↔ ProductBoundsThrough A d :=
  ⟨fun h => h.products ha,fun h => h.tubes ha⟩

theorem ray_bounds_iff (ha : ∀ k, Kinematics (A k)) :
    RayBoundsThrough A d ↔ ProductBoundsThrough A d := by
  constructor
  · intro h n hn i f
    obtain ⟨y,hy,he⟩ := h hn i
    exact (Forward.ray_iff (fun k => Forward.conserved_support ((ha k).spectrum i)) hy).mp
      he (product f)
  intro h n hn i
  obtain ⟨y,hy⟩ := Forward.directions_nonempty (afterFirst n)
  exact ⟨_,hy,(Forward.ray_iff (fun k => Forward.conserved_support ((ha k).spectrum i)) hy).mpr
    (product_bound _ (h hn i))⟩

theorem diagonal_ray_iff (ha : ∀ k, Kinematics (A k)) :
    DiagonalThrough A d ↔ RayBoundsThrough A (2*d) :=
  by
    rw [ray_bounds_iff ha]
    exact ⟨fun h => h.products ha,ProductBoundsThrough.diagonal⟩

theorem weak_interior_iff (ha : ∀ k, Kinematics (S k)) (k : Kinematics D) (d : ℕ) :
    WeakThrough S D d ↔ RayBoundsThrough S d ∧ TubeGermsThrough S atTop D d := by
  rw [ray_bounds_iff ha]
  exact ⟨fun h => ⟨h.bounds,TubeLimitThrough.germs h.tubes⟩,
    fun h => TubeGermsThrough.weak h.2 h.1 (Eventually.of_forall ha) k⟩

theorem WeakLimitThrough.simultaneous {L : Filter I} (w : WeakLimitThrough A L D d)
    (hb : ProductBoundsThrough A d) (ha : ∀ k, Kinematics (A k))
    (hn : n ≤ d) (i : Fin n → Index r)
    {X : Type*} {M : Filter X} {u : X → I} (hu : Tendsto u M L)
    {y : X → RealPoints n} (hy : Tendsto y M (𝓝[Directions (afterFirst n)] 0))
    {g : X → Test n} {f : Test n} (hf : Tendsto g M (𝓝 f)) :
    Tendsto (fun x => Forward.pairing (tubeValue (A (u x)) i) (g x) (y x)) M
      (𝓝 (D i (transport n f))) :=
  Forward.simultaneous (fun k => Forward.conserved_support ((ha k).spectrum i))
    (hb hn i) (w hn i) hu hy hf

theorem GramConvergence.simultaneous {ha : ∀ k, WightmanAxioms (S k)} {h : WightmanAxioms D}
    (w : GramConvergence ha h V d) (hb : RayBoundsThrough S (2*d))
    (hn : n ≤ 2*d) (i : Fin n → Index r)
    {X : Type*} {M : Filter X} {u : X → ℕ} (hu : Tendsto u M atTop)
    {y : X → RealPoints n} (hy : Tendsto y M (𝓝[Directions (afterFirst n)] 0))
    {g : X → Test n} {f : Test n} (hf : Tendsto g M (𝓝 f)) :
    Tendsto (fun x => Forward.pairing (tubeValue (S (u x)) i) (g x) (y x)) M
      (𝓝 (D i (transport n f))) := by
  have hk := fun k => (ha k).kinematics
  have b : ProductBoundsThrough S (2*d) := by exact (ray_bounds_iff hk).mp hb
  have e : WeakThrough S D (2*d) := by exact (finite_gram_iff (ProductBoundsThrough.diagonal b) ha h V).mp w
  exact WeakLimitThrough.simultaneous e b hk hn i hu hy hf

end ComponentData
end TensorWightman.QFT
