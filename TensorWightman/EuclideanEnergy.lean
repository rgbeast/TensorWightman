module

public import TensorWightman.RationalShifts
public import TensorWightman.TimeTransport

@[expose] public section

/-!
# The self-adjoint Hamiltonian on the local reflection space

The closed span of pairs of sample vectors and forward differences
constructs a graph from the local Gram matrix. Under a Wightman origin
hypothesis this graph is the graph of a positive self-adjoint operator.
A unitary comparison identifies the entire graph with the physical one.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT
open Profile Tube Multi JointVacuum EuclideanStates
open Fields (Index)
open Unbounded

namespace EuclideanStates.ReflectionData

variable {I : Type} (P : ReflectionData I)

theorem matrix_ext {A B : P.Hilbert →L[ℂ] P.Hilbert}
    (he : ∀ i j, ⟪P.vector i,A (P.vector j)⟫_ℂ = ⟪P.vector i,B (P.vector j)⟫_ℂ) : A = B := by
  apply ContinuousLinearMap.ext_on P.total
  rintro _ ⟨j,rfl⟩
  refine sub_eq_zero.mp (P.total.test _ (fun i => ?_))
  rw [inner_sub_right,he,sub_self]

/-- All inputs to this predicate are internal to the reflection data.
It is a theorem for the sampled Schwinger function of a Wightman family. -/
def EnergyReconstruction {V : Windows I} (R : ReflectionData (Sample V)) : Prop :=
  (∀ i, Tendsto (R.difference i) atTop (𝓝 (R.column i))) ∧
  ∃! H : R.Hilbert →ₗ.[ℂ] R.Hilbert, H.graph = R.energyGraph ∧ IsSelfAdjoint H ∧
    ∀ x y, (x,y) ∈ H.graph → 0 ≤ (⟪x,y⟫_ℂ).re

end EuclideanStates.ReflectionData

namespace ComponentData.WightmanAxioms
variable {Tag : Type} {r : Tag → ℕ} {D : Kernels r} (h : WightmanAxioms D)
    (V : Windows (Index r)) {s : ℝ}

def osHeat (s : ℝ) := h.reconstruct.data.transfer h.osUnitary s

theorem os_heat_apply (hs : 0 ≤ s) (i : UpperConfig r) :
    h.osHeat s (h.reflected.vector i) =
      h.reflected.vector ⟨Multi.translate (s,0) i.val,i.property.translate (v := (s,0)) hs⟩ := by
  apply h.osUnitary.injective
  rw [osHeat,h.reconstruct.data.transfer_eq,h.os_vector,h.os_vector]
  exact (h.os_time i.property hs).symm

theorem os_heat_unique (hs : 0 ≤ s) :
    ∃! T : h.reflected.Hilbert →L[ℂ] h.reflected.Hilbert, ∀ i : UpperConfig r,
      T (h.reflected.vector i) =
        h.reflected.vector ⟨Multi.translate (s,0) i.val,i.property.translate (v := (s,0)) hs⟩ := by
  refine ⟨h.osHeat s,h.os_heat_apply hs,fun T hT => ?_⟩
  apply ContinuousLinearMap.ext_on h.reflected.total
  rintro _ ⟨i,rfl⟩
  exact (hT i).trans (h.os_heat_apply hs i).symm

def sampledHeat (s : ℝ) := h.reconstruct.data.transfer (h.sampledUnitary V) s

theorem sampled_matrix (hs : 0 ≤ s) (i j : Sample V) :
    ⟪(h.sampled V).vector i,h.sampledHeat V s ((h.sampled V).vector j)⟫_ℂ =
      h.evaluate (theta (configuration i) + Multi.translate (s,0) (configuration j)) := by
  rw [← (h.sampledUnitary V).inner_map_map,sampledHeat,h.reconstruct.data.transfer_eq,
    h.sampled_vector,h.sampled_vector,← h.os_time (upper j) hs]
  exact h.os_inner (upper i) ((upper j).translate (v := (s,0)) hs)

theorem sampled_heat_unique (hs : 0 ≤ s) :
    ∃! T : (h.sampled V).Hilbert →L[ℂ] (h.sampled V).Hilbert, ∀ i j : Sample V,
      ⟪(h.sampled V).vector i,T ((h.sampled V).vector j)⟫_ℂ =
        h.evaluate (theta (configuration i) + Multi.translate (s,0) (configuration j)) :=
  ⟨h.sampledHeat V s,h.sampled_matrix V hs,fun _ ht =>
    (h.sampled V).matrix_ext fun i j => (ht i j).trans (h.sampled_matrix V hs i j).symm⟩

def sampledTime := h.reconstruct.data.physicalTime (h.sampledUnitary V)

abbrev sampledHamiltonian := (h.sampledTime V).generator

theorem graph_comparison (x y : (h.sampled V).Hilbert) :
    (x,y) ∈ (h.sampled V).energyGraph ↔
      (h.sampledUnitary V x,h.sampledUnitary V y) ∈ h.reconstruct.data.hamiltonian.graph := by
  rw [← h.sampled_graph V]
  exact pairs_iff (h.sampledUnitary V) (h.sampled_vector V) (h.column_eq V) x y

theorem sampled_hamiltonian : (h.sampledHamiltonian V).graph = (h.sampled V).energyGraph := by
  ext ⟨x,y⟩
  exact (h.reconstruct.data.physical_graph (h.sampledUnitary V) x y).trans
    (h.graph_comparison V x y).symm

theorem sampled_derivative (x y : (h.sampled V).Hilbert) :
    (x,y) ∈ (h.sampled V).energyGraph ↔
      HasDerivWithinAt (fun t => h.sampledHeat V t x) (-y) (Ici 0) 0 := by
  rw [← h.sampled_hamiltonian V]
  exact h.reconstruct.data.transfer_graph (h.sampledUnitary V) x y

theorem energy_reconstruction : (h.sampled V).EnergyReconstruction := by
  refine ⟨h.column_converges V,h.sampledHamiltonian V,
    ⟨h.sampled_hamiltonian V,(h.sampledTime V).self_adjoint,?_⟩,?_⟩
  · intro x y hxy
    rw [h.sampled_hamiltonian] at hxy
    rw [← (h.sampledUnitary V).inner_map_map]
    exact h.reconstruct.data.energy_nonnegative ((h.graph_comparison V x y).mp hxy)
  intro H hH
  have he := hH.1.trans (h.sampled_hamiltonian V).symm
  exact le_antisymm (LinearPMap.le_of_le_graph he.le) (LinearPMap.le_of_le_graph he.ge)

end ComponentData.WightmanAxioms
end TensorWightman.QFT
