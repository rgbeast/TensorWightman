module

public import TensorWightman.GeneratorDomain

@[expose] public section

/-!
# Positive energy and the exact ground space

Translations along every future causal direction have nonnegative
generator. For every strictly timelike future direction, equality in
the quadratic form already forces the vector onto the vacuum line.
This argument allows continuous spectrum accumulating at zero.
-/

noncomputable section
open MeasureTheory Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.Last
open Profile

lemma inner_split (p v : H4) :
    ⟪p,v⟫_ℝ = ⟪spatial p,spatial v⟫_ℝ + p 3 * v 3 := by
  simp [PiLp.inner_apply,Fin.sum_univ_four,Fin.sum_univ_three,spatial,mul_comm]

lemma inner_lower {p : H4} (hp : p ∈ futureSet) (v : H4) :
    p 3 * (v 3 - ‖spatial v‖) ≤ ⟪p,v⟫_ℝ := by
  rw [inner_split]
  have hl := (abs_le.mp (abs_real_inner_le_norm (spatial p) (spatial v))).1
  have hm := mul_le_mul_of_nonneg_right (show ‖spatial p‖ ≤ p 3 from hp)
    (norm_nonneg (spatial v))
  linarith

lemma frequency_positive {p v : H4} (hp : p ∈ futureSet) (hv : v ∈ futureSet) :
    0 ≤ (frequency v p).re :=
  le_trans (mul_nonneg (le_trans (norm_nonneg _) hp)
    (sub_nonneg.mpr hv)) (inner_lower hp v)

lemma zero_of_time_zero {p : H4} (hp : p ∈ futureSet) (he : p 3 = 0) : p = 0 := by
  have hs : spatial p = 0 := norm_eq_zero.mp (le_antisymm (le_trans hp he.le) (norm_nonneg _))
  ext i
  fin_cases i
  · exact congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 0) hs
  · exact congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 1) hs
  · exact congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 2) hs
  · exact he

lemma zero_of_frequency {p v : H4} (hp : p ∈ futureSet) (hv : ‖spatial v‖ < v 3)
    (he : (frequency v p).re = 0) : p = 0 := by
  apply zero_of_time_zero hp
  by_contra h
  have ht := lt_of_le_of_ne (le_trans (norm_nonneg _) hp) (Ne.symm h)
  exact (lt_irrefl (0 : ℝ)) ((mul_pos ht (sub_pos.mpr hv)).trans_le
    ((inner_lower hp v).trans he.le))

namespace Data
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (d : Data E) {u y : E} {v : H4}

lemma ae_future (u : E) : ∀ᵐ p ∂(d.J.diagonal u), p ∈ futureSet := by
  rw [ae_iff]
  apply (Wightman.FieldsOn.null_projection d future_closed.isOpen_compl.measurableSet u).mpr
  rw [d.positiveEnergy]
  rfl

lemma form_integral (hy : (u,y) ∈ (d.generator v).graph) :
    (⟪u,y⟫_ℂ).re = ∫ p, (frequency v p).re ∂(d.J.diagonal u) := by
  rw [d.expectation hy]
  exact (integral_re ((d.finite_moment hy).integrable (by norm_num))).symm

theorem generator_nonnegative (hv : v ∈ futureSet) (hy : (u,y) ∈ (d.generator v).graph) :
    0 ≤ (⟪u,y⟫_ℂ).re := by
  rw [d.form_integral hy]
  exact integral_nonneg_of_ae ((d.ae_future u).mono fun _ hp => frequency_positive hp hv)

lemma vacuum_of_support (ha : ∀ᵐ p ∂(d.J.diagonal u), p = 0) : d.o.P u = u := by
  rw [← d.vacuum_projection, d.projection_cut Cluster.origin]
  let h := d.laws.law u
  have he : (d.J.diagonal u).restrict {0} = d.J.diagonal u :=
    Measure.restrict_eq_self_of_ae_mem ha
  apply ext_inner_right ℂ
  intro z
  have hh := h.cross_set MeasurableSet.univ z
  rw [h.cut_univ,Measure.restrict_univ] at hh
  rw [Law.cross_set,hh]
  exact congrArg (fun μ => ∫ p, h.cross z p ∂μ) he

theorem zero_form_iff (hv : ‖spatial v‖ < v 3) (hy : (u,y) ∈ (d.generator v).graph) :
    (⟪u,y⟫_ℂ).re = 0 ↔ d.o.P u = u := by
  constructor
  · intro he
    rw [d.form_integral hy] at he
    have hi := ((d.finite_moment hy).integrable (by norm_num)).re
    have hz := (integral_eq_zero_iff_of_nonneg_ae
      ((d.ae_future u).mono fun _ hp => frequency_positive hp hv.le) hi).mp he
    apply d.vacuum_of_support
    filter_upwards [d.ae_future u,hz] with p hp hp'
    exact zero_of_frequency hp hv hp'
  intro he
  have hm : (u,(0:E)) ∈ (d.generator v).graph := by
    rw [← he,d.o.project]
    simpa only [Prod.smul_mk,smul_zero] using!
      (d.generator v).graph.smul_mem ⟪d.o.Ω,u⟫_ℂ (d.generator_vacuum v)
  have hz := ((d.generator_graph _ _ _).mp hy).unique ((d.generator_graph _ _ _).mp hm)
  rw [smul_right_injective E Complex.I_ne_zero hz,inner_zero_right]
  rfl

theorem generator_kernel (hv : ‖spatial v‖ < v 3) (u : E) :
    (u,0) ∈ (d.generator v).graph ↔ ∃ c : ℂ, u = c • d.o.Ω := by
  constructor
  · intro hu
    exact ⟨⟪d.o.Ω,u⟫_ℂ,((d.zero_form_iff hv hu).mp (by simp)).symm⟩
  rintro ⟨c,rfl⟩
  simpa only [Prod.smul_mk,smul_zero] using!
    (d.generator v).graph.smul_mem c (d.generator_vacuum v)

lemma time_timelike : ‖spatial timeAxis‖ < timeAxis 3 := by
  have he : spatial timeAxis = 0 := by ext i; fin_cases i <;> rfl
  rw [he,norm_zero]
  exact zero_lt_one

lemma frequency_time (p : H4) : frequency timeAxis p = (p 3 : ℂ) := by
  rw [frequency,timeAxis,pairing]
  change ((mink (1,0) (p 3,-p 0,-p 1,-p 2) : ℝ) : ℂ) = _
  simp [mink,Pairing.dot]

theorem energy_domain (u : E) : u ∈ d.hamiltonian.domain ↔
    MemLp (fun p : H4 => (p 3 : ℂ)) 2 (d.J.diagonal u) := by
  rw [hamiltonian,d.domain_iff,funext frequency_time]

theorem energy_nonnegative (hy : (u,y) ∈ d.hamiltonian.graph) : 0 ≤ (⟪u,y⟫_ℂ).re :=
  d.generator_nonnegative time_timelike.le hy

theorem ground_space (u : E) :
    (u,0) ∈ d.hamiltonian.graph ↔ ∃ c : ℂ, u = c • d.o.Ω :=
  d.generator_kernel time_timelike u

end Data
end TensorWightman.QFT.Last
