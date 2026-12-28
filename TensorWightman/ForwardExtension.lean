module

public import TensorWightman.ForwardGrowth

@[expose] public section

/-!
# Full and difference tubes

The conventional absolute tube includes a condition on the first
imaginary point. The larger difference tube drops that condition.
The two constructions agree on their common domain when the joint
distribution has conserved total momentum.
-/

noncomputable section
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.Forward
open Profile Tube JointVacuum
open Scalar.TimeFirst (transport Test)

variable {n : ℕ} {J K : Set (Fin n)} {T : Functional n}

lemma carrier_mono (h : J ⊆ K) : carrier J ⊆ carrier K :=
  fun _ hp => ⟨hp.1,fun i hi => hp.2 i (fun he => hi (h he))⟩

lemma directions_anti (h : J ⊆ K) : Directions K ⊆ Directions J :=
  fun _ hy i hi => hy i (h hi)

lemma domain_anti (h : J ⊆ K) : domain K ⊆ domain J := preimage_mono (directions_anti h)

theorem Supported.mono (h : Supported J T) (he : J ⊆ K) : Supported K T :=
  fun F hc hz => h F hc fun p hp => hz p (carrier_mono he hp)

theorem Supported.agree (h : Supported J T) (he : J ⊆ K) :
    EqOn (kernel J T) (kernel K T) (domain K) := by
  intro z hz
  apply germ_eq h (carrier_closed J)
  intro p hp
  exact (Residual.packet_near (phase_interior (domain_anti he hz)) hp).trans
    (Residual.packet_near (phase_interior hz) (carrier_mono he hp)).symm

/-- The compact-height estimate uses a single exponent on the entire tube. -/
structure Extension (J : Set (Fin n)) (T : Functional n) (G : ComplexPoints n → ℂ) : Prop where
  holomorphic : DifferentiableOn ℂ G (domain J)
  growth : ∃ N : ℕ, ∀ K : Set (RealPoints n), IsCompact K → K ⊆ Directions J →
    ∃ C : ℝ, 0 < C ∧ ∀ x y : RealPoints n, y ∈ K → ‖G (point x y)‖ ≤ C * (1 + ‖x‖)^N
  boundary : ∀ f : Test n, ∀ y ∈ Directions J,
    Tendsto (fun s : ℝ => ∫ x, G (point x (s • y)) * f x) (𝓝[>] 0) (𝓝 (T (transport n f)))

theorem Supported.extension (h : Supported J T) : Extension J T (kernel J T) :=
  ⟨kernel_holomorphic J T,h.compact_growth,fun f _ hy => h.boundary f hy⟩

theorem Extension.restrict {G : ComplexPoints n → ℂ} (h : Extension J T G)
    (he : J ⊆ K) : Extension K T G := by
  obtain ⟨N,hN⟩ := h.growth
  exact ⟨h.holomorphic.mono (domain_anti he),
    ⟨N,fun _ hk hu => hN _ hk (hu.trans (directions_anti he))⟩,
    fun f _ hy => h.boundary f _ (directions_anti he hy)⟩

theorem absolute_tube (h : TailSupport T) : Extension univ T (kernel univ T) :=
  (full_support h).extension

theorem difference_tube (h : Carriers.OnCompact (conservedCone n)
    (T.comp (toPosition n).toContinuousLinearMap)) :
    Extension (afterFirst n) T (kernel (afterFirst n) T) :=
  (conserved_support h).extension

theorem tube_agreement (h : Carriers.OnCompact (conservedCone n)
    (T.comp (toPosition n).toContinuousLinearMap)) :
    EqOn (kernel (afterFirst n) T) (kernel univ T) (domain univ) :=
  (conserved_support h).agree (subset_univ _)

end TensorWightman.QFT.Forward

namespace TensorWightman.QFT.ComponentData
open Profile Tube JointVacuum Forward
open Fields (Index)

variable {Tag : Type} {r : Tag → ℕ} {D : Kernels r} {n : ℕ}

theorem Kinematics.tube (h : Kinematics D) (i : Fin n → Index r) :
    Extension (afterFirst n) (D i) (kernel (afterFirst n) (D i)) :=
  difference_tube (h.spectrum i)

theorem Kinematics.tube_growth (h : Kinematics D) (i : Fin n → Index r) :
    ∃ C : ℝ, ∃ N : ℕ, 0 < C ∧ Estimate (afterFirst n) (D i) C N :=
  (conserved_support (h.spectrum i)).growth

end TensorWightman.QFT.ComponentData
