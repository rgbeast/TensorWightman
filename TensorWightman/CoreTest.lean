module

public import TensorWightman.HeatMatrix
public import TensorWightman.TimeTransport

@[expose] public section

/-!
# Testing the Rayleigh bound on a graph core

A positive lower bound away from the vacuum is equivalent to
positivity of the energy matrix minus the proposed bound times the
vacuum-subtracted Gram matrix. The vacuum itself may occur in the list.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.Last.Data
open Profile Reconstruction Unbounded

variable {I : Type} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (d : Data E) {u v y z : E}

lemma energy_symmetric (hu : (u,y) ∈ d.hamiltonian.graph) (hv : (v,z) ∈ d.hamiltonian.graph) :
    ⟪y,v⟫_ℂ = ⟪u,z⟫_ℂ := by
  obtain ⟨a,ha,hb⟩ := d.hamiltonian.mem_graph_iff.mp hu
  obtain ⟨b,hc,hd⟩ := d.hamiltonian.mem_graph_iff.mp hv
  dsimp only at ha hb hc hd
  rw [← ha,← hb,← hc,← hd]
  exact (d.along timeAxis).symmetric a b

lemma energy_excited (hu : (u,y) ∈ d.hamiltonian.graph) : ⟪d.o.Ω,y⟫_ℂ = 0 :=
  (d.energy_symmetric (d.generator_vacuum timeAxis) hu).symm.trans (inner_zero_left _)

lemma energy_centered (hu : (u,y) ∈ d.hamiltonian.graph) :
    (d.o.Q u,y) ∈ d.hamiltonian.graph := by
  have hp : (d.o.P u,0) ∈ d.hamiltonian.graph :=
    (d.ground_space _).mpr ⟨_,d.o.project _⟩
  change (u - d.o.P u,y) ∈ d.hamiltonian.graph
  simpa only [Prod.mk_sub_mk,sub_zero] using! d.hamiltonian.graph.sub_mem hu hp

lemma remove_vacuum (u v : E) :
    ⟪u,d.o.Q v⟫_ℂ = ⟪u,v⟫_ℂ - ⟪u,d.o.Ω⟫_ℂ * ⟪d.o.Ω,v⟫_ℂ := by
  change ⟪u,v - d.o.P v⟫_ℂ = _
  rw [inner_sub_right,d.o.project,inner_smul_right,mul_comm]

lemma centered_left {y : E} (u : E) (hy : ⟪d.o.Ω,y⟫_ℂ = 0) :
    ⟪d.o.Q u,y⟫_ℂ = ⟪u,y⟫_ℂ := by
  change ⟪u - d.o.P u,y⟫_ℂ = _
  rw [inner_sub_left,d.o.project,inner_smul_left,hy,mul_zero,sub_zero]

def adjusted (b : ℝ) : E × E →L[ℂ] E :=
  ContinuousLinearMap.snd ℂ E E - (b : ℂ) • d.o.Q.comp (ContinuousLinearMap.fst ℂ E E)

lemma adjusted_value (u y : E) (b : ℝ) :
    ⟪u,d.adjusted b (u,y)⟫_ℂ = ⟪u,y⟫_ℂ - (b : ℂ) * ↑(‖d.o.Q u‖^2) := by
  change ⟪u,y - (b : ℂ) • d.o.Q u⟫_ℂ = _
  rw [inner_sub_right,inner_smul_right,← d.centered_left u (d.o.orthogonal u),
    Complex.ofReal_pow,inner_self_eq_norm_sq_to_K]
  rfl

theorem adjusted_iff (b : ℝ) :
    d.J.projection {p | p 3 ∈ Ioo 0 b} = 0 ↔
      ∀ a ∈ d.hamiltonian.graph, 0 ≤ (⟪a.1,d.adjusted b a⟫_ℂ).re ∧
        (⟪a.1,d.adjusted b a⟫_ℂ).im = 0 := by
  rw [d.energy_gap_iff]
  constructor
  · rintro h ⟨x,w⟩ hw
    have he := h _ _ (d.energy_centered hw) (d.o.orthogonal _)
    rw [d.centered_left _ (d.energy_excited hw)] at he
    have hi : (⟪x,w⟫_ℂ).im = 0 :=
      Complex.conj_eq_iff_im.mp ((inner_conj_symm _ _).trans (d.energy_symmetric hw hw))
    dsimp only
    rw [d.adjusted_value,← Complex.ofReal_mul,Complex.sub_re,Complex.ofReal_re,
      Complex.sub_im,Complex.ofReal_im,hi,sub_zero]
    exact ⟨sub_nonneg.mpr he,rfl⟩
  intro h x w hw hx
  have hq : d.o.Q x = x := by
    change x - d.o.P x = x
    rw [d.o.project,hx,zero_smul,sub_zero]
  have he := (h (x,w) hw).1
  dsimp only at he
  rwa [d.adjusted_value,hq,← Complex.ofReal_mul,Complex.sub_re,Complex.ofReal_re,sub_nonneg] at he

theorem energy_matrix_iff {x y : I → E} (h : pairSpan x y = d.hamiltonian.graph) (b : ℝ) :
    d.J.projection {p | p 3 ∈ Ioo 0 b} = 0 ↔
      MatrixPositive (fun i j => ⟪x i,y j⟫_ℂ -
        (b : ℂ) * (⟪x i,x j⟫_ℂ - ⟪x i,d.o.Ω⟫_ℂ * ⟪d.o.Ω,x j⟫_ℂ)) := by
  rw [d.adjusted_iff,← h]
  refine (matrix_closure (fun i => (x i,y i)) (ContinuousLinearMap.fst ℂ E E)
    (d.adjusted b)).symm.trans ?_
  apply iff_of_eq
  apply congrArg MatrixPositive
  funext i j
  change ⟪x i,y j - (b : ℂ) • d.o.Q (x j)⟫_ℂ = _
  rw [inner_sub_right,inner_smul_right,d.remove_vacuum]

end TensorWightman.QFT.Last.Data
