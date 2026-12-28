module

public import TensorWightman

@[expose] public section

/-!
# What rational Euclidean data determine

The windows may depend on the entire tuple of field components.
The input includes Wightman admissibility of each distribution family.
-/

set_option autoImplicit false
noncomputable section
open TensorWightman TensorWightman.QFT Set
open ComponentData JointVacuum EuclideanStates
open Fields (Index)
open scoped Real

namespace EuclideanClient
variable {Tag : Type} {r : Tag → ℕ} {D B : Kernels r}
    (h : WightmanAxioms D) (k : WightmanAxioms B) (V : Windows (Index r))

-- Keeping at most two fields on each side retains the full four-point data.
example : h.GramThrough k V 2 ↔ SameThrough D B 4 := h.gram_through_iff k V

-- A local polynomial of degree at most two is tested with arbitrary spectators.
example {I : Type} [Fintype I] {p : I → ComponentList r} {c : I → ℂ}
    (he : h.GramThrough k V 2) (hp : ∀ i, Cluster.Compact (p i))
    (hd : ∀ i, (p i).length ≤ 2) : Identity D p c ↔ Identity B p c :=
  h.gram_identities k V he hp hd

-- The full sample matrix determines the graph, including its domain.
example : (h.sampled V).EnergyReconstruction := h.energy_reconstruction V

example (x y : (h.sampled V).Hilbert) :
    (x,y) ∈ (h.sampled V).energyGraph ↔
      (h.sampledUnitary V x,h.sampledUnitary V y) ∈ h.reconstruct.data.hamiltonian.graph :=
  h.graph_comparison V x y

variable {M : Model (TensorLabels.Space r)} (m : Represents D M)

include m in
example {b : ℝ} (hb : 0 < b) :
    M.data.J.projection {p | p ≠ 0 ∧ Last.square p < b^2} = 0 ↔
      ∀ a, checkEnergy (h.sampled V).gram b a :=
  (h.gram_mass_iff V m hb).trans (countable_bound _ _)

end EuclideanClient
