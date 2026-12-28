module

public import TensorWightman.BasisCorrespondence
public import TensorWightman.LocalCyclicity

@[expose] public section

/-!
# Tensor Wightman axioms on a bare family of distributions

The inputs are a rank per species and a joint scalar tempered
distribution per index tuple. Every axiom below is a test on that
family. The two blocks in the cluster axiom are in their original
order. No label space, words, operators or spectral measures are inputs.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.ComponentData
open Profile Tube Reconstruction JointVacuum
open Fields (Index)
open TensorLabels (Space component labels adjoint coefficient)
open Corr (SpaceTest)

variable {Tag : Type} {r : Tag → ℕ} {n m : ℕ}

/-- Component form of the bosonic distribution axioms in 3+1 dimensions.
Temperedness is the type of `D`. Normalization and positivity include arity zero. -/
structure WightmanAxioms (D : Kernels r) : Prop where
  normalized : ∀ i : Fin 0 → Index r, D i (product 0) = 1
  positivity : MatrixPositive (fun a b => ordered D (packetStar a) b)
  covariance : ∀ {n : ℕ} (g : Frame) (i : Fin n → Index r) (F : JointTest n),
    (∑ b : Indices i, (∏ k, coefficient (i k) (b k) g.lin) *
      D (reindex i b) (act n g F)) = D i F
  locality : ∀ {n : ℕ} (i : Fin (n+2) → Index r) (k : Fin (n+1)) (F : JointTest (n+2)),
    HasCompactSupport ⇑F → tsupport F ⊆ spacelike k →
      D i F = D (i ∘ adjacent k) (permute (adjacent k) F)
  spectrum : ∀ {n : ℕ} (i : Fin n → Index r), Carriers.OnCompact (conservedCone n)
    ((D i).comp (toPosition n).toContinuousLinearMap)
  cluster : Clustering D

/-- Direct comparison on vacuum expectations of products of smeared
field components. Recovery on every joint test will follow. -/
structure Represents (D : Kernels r) (M : Model (Space r)) : Prop where
  adjoint : M.fields.adjointLabel = TensorLabels.adjoint r
  action : ∀ g, M.fields.onLabels g = (labels r).onLabel (M.frame g)
  vacuum : ∀ {n : ℕ} (i : Fin n → Index r) (f : Fin n → SpaceTest),
    M.fields.vacuumWord (wordAt (component ∘ i) f) = D i (product f)

variable {D : Kernels r} {M N : Model (Space r)}

theorem matrix_mixed (D : Kernels r) :
    MatrixPositive (fun a b => ordered D (packetStar a) b) ↔ KernelPositive (mixed D) := by
  rw [← matrix_iff,show mixed D = _ from funext fun a => funext (mixed_ordered D a)]

theorem wightman_iff (X : Data r) : WightmanAxioms X.D ↔ X.Axioms := by
  constructor
  · intro h
    exact ⟨h.covariance,h.locality,h.spectrum,(ordered_cluster_iff X).mp h.cluster⟩
  intro h
  exact ⟨X.normalized,(matrix_mixed _).mpr X.positive,h.covariant,h.locality,h.spectrum,
    (ordered_cluster_iff X).mpr h.cluster⟩

namespace WightmanAxioms
variable (h : WightmanAxioms D)

def data (h : WightmanAxioms D) : Data r where
  D := D
  normalized := h.normalized
  positive := (matrix_mixed D).mp h.positivity

include h in
theorem hermitian (i : Fin n → Index r) (F : JointTest n) :
    D (i ∘ Fin.rev) (daggerTest n F) = conj (D i F) :=
  hermiticity h.data.positive ⟨n,i,F⟩

theorem axioms : h.data.Axioms := (wightman_iff _).mp h

theorem words : Conditions h.data.distributions.words (labels r) :=
  h.data.word_iff.mp h.axioms

def reconstruct (h : WightmanAxioms D) : Model (Space r) := Data.model h.axioms

theorem joint_recovery (i : Fin n → Index r) :
    h.reconstruct.distribution (component ∘ i) = D i := Data.recovery h.axioms i

theorem represents : Represents D h.reconstruct where
  adjoint := rfl
  action := fun _ => rfl
  vacuum := by
    intro n i f
    rw [← Model.distribution_product,h.joint_recovery]

theorem separable [Countable Tag] : TopologicalSpace.SeparableSpace h.reconstruct.Space :=
  Data.separable h.axioms

end WightmanAxioms

namespace Represents
variable (h : Represents D M)

include h in
theorem recovery (i : Fin n → Index r) :
    M.distribution (component ∘ i) = D i := by
  apply product_ext
  intro f
  rw [M.distribution_product,h.vacuum]

include h in
theorem compatible : Cluster.Compatible M.fields (labels r) where
  labels := h.action
  adjoint := by
    intro g u
    rw [h.adjoint]
    exact TensorLabels.compatible ⟨g,0⟩ u

theorem involution (h : Represents D M) : Involutive M.fields.adjointLabel := by
  rw [h.adjoint]
  exact TensorLabels.involutive _

include h in
theorem axioms : WightmanAxioms D := by
  let S := M.distributions h.involution
  have he : @D = @onBasis _ r S := funext fun n => funext fun i => (h.recovery i).symm
  have ha : S.A = TensorLabels.adjoint r := h.adjoint
  rw [he]
  exact (wightman_iff (ofDistributions S ha)).mpr
    ((onBasis_axioms S ha).mpr (M.standard _ h.compatible))

include h in
theorem represents_data (X : Data r) (he : @Data.D _ _ X = @D) : X.Represents M where
  hermitian := fun i => by rw [h.adjoint,TensorLabels.hermitian]
  tensor := fun g i => by rw [h.action]; exact TensorLabels.transform_component _ _
  vacuum := fun i => (h.recovery i).trans (by rw [he])

include h in
theorem realizes (w : WightmanAxioms D) :
    M.Realizes w.data.distributions (labels r) :=
  (h.represents_data w.data rfl).realizes

include h in
theorem strongly_continuous : Continuous (fun p : Frame × M.Space => M.poincare p.1 p.2) :=
  (h.realizes h.axioms).joint_poincare (TensorLabels.regular r)

include h in
theorem unique_unitary (k : Represents D N) :
    ∃! U : M.Space ≃ₗᵢ[ℂ] N.Space, Model.Intertwines (M := M) (N := N) U :=
  (h.realizes h.axioms).unique_intertwiner (k.realizes h.axioms)

end Represents

/-- Exact equivalence, with one direction using only products as input. -/
theorem realization_iff (D : Kernels r) :
    WightmanAxioms D ↔ ∃ M : Model (Space r), Represents D M :=
  ⟨fun h => ⟨h.reconstruct,h.represents⟩,fun ⟨_,h⟩ => h.axioms⟩

/-- Existence with joint recovery and uniqueness from product expectations. -/
theorem reconstruction (h : WightmanAxioms D) :
    ∃ M : Model (Space r), Represents D M ∧
      (∀ {n : ℕ} (i : Fin n → Index r), M.distribution (component ∘ i) = D i) ∧
      Continuous (fun p : Frame × M.Space => M.poincare p.1 p.2) ∧
      ∀ N : Model (Space r), Represents D N →
        ∃! U : M.Space ≃ₗᵢ[ℂ] N.Space, Model.Intertwines (M := M) (N := N) U :=
  ⟨h.reconstruct,h.represents,h.joint_recovery,h.represents.strongly_continuous,
    fun _ hn => h.represents.unique_unitary hn⟩

end TensorWightman.QFT.ComponentData
