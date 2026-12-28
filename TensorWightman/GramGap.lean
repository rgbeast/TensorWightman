module

public import TensorWightman.EuclideanEnergy
public import TensorWightman.CoreTest

@[expose] public section

/-!
# A sharp gap test using only the local rational Gram matrix

The entrywise forward differences converge for Wightman data. Their
limits form the energy matrix on a graph core. This gives an exact
test for the open energy band in terms of an unshifted reflection Gram
matrix, with no queries outside the chosen windows.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT
open Profile Tube Multi JointVacuum EuclideanStates Reconstruction
open Fields (Index)
open ComponentData (embed)

namespace EuclideanStates

variable {J : Type} {V : Windows J}

def emptySample (V : Windows J) : Sample V := by
  have h : embed (n := 0) Fin.elim0 ∈ (V (n := 0) Fin.elim0).region := by
    obtain ⟨x,hx⟩ := (V (n := 0) Fin.elim0).nonempty
    rwa [show embed (n := 0) Fin.elim0 = x from Subsingleton.elim _ _]
  exact ⟨0,Fin.elim0,Fin.elim0,h⟩

variable (G : Sample V → Sample V → ℂ)

def quotient (i j : Sample V) (k : ℕ) : ℂ :=
  ((stepSize k : ℝ)⁻¹ : ℂ) * (G i j - G i (nextSample j k))

def energyMatrix (i j : Sample V) : ℂ := limUnder atTop (quotient G i j)

def centeredGram (i j : Sample V) : ℂ :=
  G i j - G i (emptySample V) * G (emptySample V) j

def GramBound (b : ℝ) : Prop :=
  MatrixPositive (fun i j => energyMatrix G i j - (b : ℂ) * centeredGram G i j)

namespace ReflectionData
variable (P : ReflectionData (Sample V))

theorem quotient_eq (i j : Sample V) (k : ℕ) :
    quotient P.gram i j k = ⟪P.vector i,P.difference j k⟫_ℂ := by
  rw [difference,← Complex.coe_smul,inner_smul_right,inner_sub_right,P.inner,P.inner,quotient]
  simp

theorem energy_value (i j : Sample V) (hc : Tendsto (P.difference j) atTop (𝓝 (P.column j))) :
    Tendsto (quotient P.gram i j) atTop (𝓝 ⟪P.vector i,P.column j⟫_ℂ) := by
  rw [funext (P.quotient_eq i j)]
  exact tendsto_const_nhds.inner hc

end ReflectionData
end EuclideanStates

namespace ComponentData.WightmanAxioms
variable {Tag : Type} {r : Tag → ℕ} {D : Kernels r} (h : WightmanAxioms D)
    (V : Windows (Index r))

theorem sampled_vacuum : h.osVector (configuration (emptySample V)) = h.reconstruct.data.o.Ω := by
  have he : configuration (emptySample V) = 0 := pack_zero _ _
  rw [he,h.empty_vector]

theorem sampled_ground (u : (h.sampled V).Hilbert) :
    (u,0) ∈ (h.sampled V).energyGraph ↔
    ∃ c : ℂ, u = c • (h.sampled V).vector (emptySample V) := by
  rw [h.graph_comparison,map_zero,h.reconstruct.data.ground_space,← h.sampled_vacuum V,
    ← h.sampled_vector]
  apply exists_congr
  intro c
  rw [← map_smul,(h.sampledUnitary V).injective.eq_iff]

lemma gram_value (i j : Sample V) :
    (h.sampled V).gram i j = ⟪h.osVector (configuration i),h.osVector (configuration j)⟫_ℂ := by
  rw [← (h.sampled V).inner,← (h.sampledUnitary V).inner_map_map,
    h.sampled_vector,h.sampled_vector]

theorem quotient_tends (i j : Sample V) :
    Tendsto (quotient (h.sampled V).gram i j) atTop
      (𝓝 ⟪h.osVector (configuration i),h.energyVector V j⟫_ℂ) := by
  have he := (h.sampled V).energy_value i j (h.column_converges V j)
  rwa [← (h.sampledUnitary V).inner_map_map,h.sampled_vector,h.column_eq] at he

theorem local_gram_iff (b : ℝ) :
    h.reconstruct.data.J.projection {p | p 3 ∈ Ioo 0 b} = 0 ↔
      GramBound (h.sampled V).gram b := by
  refine (h.reconstruct.data.energy_matrix_iff (x := fun i : Sample V =>
    h.osVector (configuration i)) (y := h.energyVector V) (h.sampled_graph V) b).trans ?_
  unfold GramBound
  apply iff_of_eq
  apply congrArg MatrixPositive
  funext i j
  rw [energyMatrix,(h.quotient_tends V i j).limUnder_eq,centeredGram,h.gram_value,
    h.gram_value,h.gram_value,h.sampled_vacuum]

theorem gram_gap_iff {M : Model (TensorLabels.Space r)} (m : Represents D M) (b : ℝ) :
    M.data.J.projection {p | p 3 ∈ Ioo 0 b} = 0 ↔
      GramBound (h.sampled V).gram b :=
  (h.transfer m b).trans (h.local_gram_iff V b)

end ComponentData.WightmanAxioms
end TensorWightman.QFT
