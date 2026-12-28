module

public import TensorWightman.AnalyticLaws
public import TensorWightman.PacketSystem

@[expose] public section

/-!
# From holomorphic tensor functions to a cyclic Wightman system

The hypotheses refer only to functions on difference tubes.
Locality is tested by a weak jump at real spacelike configurations.
The other tests use only interior values. In particular the input
does not contain a family of distributions or a Hilbert space.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.AnalyticData
open Profile Tube JointVacuum Reconstruction EuclideanStates
open Fields (Index)
open ComponentData (Kernels TestPacket Kinematics WightmanAxioms LawsThrough CovariantAt
  LocalAt reflectionEntry kinematics_reflection_iff window_cluster_iff)
open Forward (afterFirst domain)

variable {Tag : Type} {r : Tag → ℕ} {D : Kernels r} {F G : Family r}
    {V W : Windows (Index r)}

/-- All requirements are expressed on the supplied functions. -/
structure Axioms (F : Family r) (V : Windows (Index r)) : Prop where
  controlled : Regular F
  normalized : Normalized F
  covariance : Covariant F
  locality : Local F
  positive : Positive F V
  cluster : Spatial F V

theorem Represents.positive_iff (h : Represents F D)
    (hi : ∀ {n : ℕ} (i : Fin n → Index r), ShiftInvariant (D i)) (V : Windows (Index r)) :
    Positive F V ↔ MatrixPositive (fun s t : Sample V => reflectionEntry D s t) := by
  have he : (fun s t : Sample V => entry F s t) = (fun s t => reflectionEntry D s t) :=
    funext fun _ => funext fun _ => Represents.entry_eq h hi _ _
  rw [Positive,he,← matrix_countable]

theorem Represents.kinematics_iff (h : Represents F D) (V : Windows (Index r)) :
    (Normalized F ∧ Covariant F ∧ Local F ∧ Positive F V) ↔ Kinematics D := by
  rw [kinematics_reflection_iff V,← and_assoc,← and_assoc,@and_assoc (Normalized F) _ _,Represents.laws_iff h]
  have e (hl : ∀ d, LawsThrough D d) :=
    Represents.positive_iff h (fun {n} => (hl n).spectral.invariant le_rfl) V
  exact ⟨fun k => ⟨k.1,(e k.1).mp k.2⟩,fun k => ⟨k.1,(e k.1).mpr k.2⟩⟩

theorem Represents.wightman_iff (h : Represents F D) (V : Windows (Index r)) :
    Axioms F V ↔ WightmanAxioms D := by
  rw [window_cluster_iff V]
  constructor
  · intro k
    have hx := (Represents.kinematics_iff h V).mp
      ⟨k.normalized,k.covariance,k.locality,k.positive⟩
    exact ⟨hx,(Represents.spatial_iff h hx V).mp k.cluster⟩
  rintro ⟨hk,hc⟩
  obtain ⟨hn,hg,hl,hp⟩ := (Represents.kinematics_iff h V).mpr hk
  exact ⟨Represents.regular h,hn,hg,hl,hp,(Represents.spatial_iff h hk V).mpr hc⟩

theorem Axioms.boundary (h : Axioms F V) : WightmanAxioms (Regular.boundary h.controlled) :=
  (Represents.wightman_iff (Regular.represents h.controlled) V).mp h

theorem Axioms.change_windows (h : Axioms F V) (W : Windows (Index r)) : Axioms F W :=
  (Represents.wightman_iff (Regular.represents h.controlled) W).mpr h.boundary

theorem axioms_iff (F : Family r) (V : Windows (Index r)) :
    Axioms F V ↔ ∃! D : Kernels r, Represents F D ∧ WightmanAxioms D := by
  exact ⟨fun h => ⟨_,⟨Regular.represents h.controlled,h.boundary⟩,
    fun _ k => Represents.unique k.1 (Regular.represents h.controlled)⟩,
    fun ⟨_,⟨h,k⟩,_⟩ => (Represents.wightman_iff h V).mpr k⟩

theorem of_wightman (h : WightmanAxioms D) (V : Windows (Index r)) :
    Axioms (canonical D) V :=
  (Represents.wightman_iff (canonical_represents h.spectrum) V).mpr h

theorem realization_iff (F : Family r) (V : Windows (Index r)) :
    Axioms F V ↔ ∃ D : Kernels r, Represents F D ∧ ∃ X : OperatorTheory.System r, X.Matches D := by
  constructor
  · intro h
    exact ⟨_,Regular.represents h.controlled,(OperatorTheory.realization_iff _).mp h.boundary⟩
  rintro ⟨D,h,k⟩
  exact (Represents.wightman_iff h V).mpr ((OperatorTheory.realization_iff _).mpr k)

theorem Axioms.reconstruction (h : Axioms F V) :
    ∃ X : OperatorTheory.System r, Represents F X.kernels ∧ X.domain = X.borchers ∧
      (∀ (a : TestPacket r) (x : X.domain), X.joint x a.labels a.test ∈ X.domain) ∧
      ∀ Y : OperatorTheory.System r, Y.Matches X.kernels →
        ∃! U : X.E ≃ₗᵢ[ℂ] Y.E, X.Intertwines Y U := by
  obtain ⟨X,_,he,hd,hs,hu⟩ := OperatorTheory.packet_reconstruction h.boundary
  refine ⟨X,?_,hd,hs,?_⟩
  · rw [he]
    exact Regular.represents h.controlled
  rw [he]
  exact hu

end TensorWightman.QFT.AnalyticData
