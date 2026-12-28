module

public import TensorWightman.GeneratorMoment

@[expose] public section

/-!
# Exact domain and multiplier formula

Weak differentiability against the generator domain is enough by
self-adjointness. In each cyclic representation the frequency itself
provides the derivative vector whenever its second moment is finite.
-/

noncomputable section
open MeasureTheory Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate ENNReal

namespace TensorWightman.QFT
open Profile

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem UnitaryLine.weak_graph (V : UnitaryLine E) (u y : E) :
    (u,y) ∈ V.generator.graph ↔ ∀ z : V.generator.domain,
      HasDerivAt (fun t => ⟪(z : E),V.U t u⟫_ℂ) (Complex.I * ⟪(z : E),y⟫_ℂ) 0 := by
  constructor
  · intro h z
    have hd := (hasDerivAt_const (0 : ℝ) (z : E)).inner ℂ ((V.graph_iff u y).mp h)
    simpa only [inner_zero_left,add_zero,inner_smul_right] using! hd
  intro h
  have he (z : V.generator.domain) : ⟪y,(z : E)⟫_ℂ = ⟪u,V.generator z⟫_ℂ := by
    have hd := (V.derivative z).inner ℂ (hasDerivAt_const (0 : ℝ) u)
    simp only [inner_zero_right,zero_add,inner_smul_left,Complex.conj_I,V.move,map_zero] at hd
    have hn : HasDerivAt (fun t => ⟪(z : E),V.U t u⟫_ℂ)
        (Complex.I * ⟪(z : E),y⟫_ℂ) (-0) := by rw [neg_zero]; exact h z
    have hs := hn.scomp (0 : ℝ) (hasDerivAt_id' (0 : ℝ)).neg
    simp only [neg_smul,one_smul] at hs
    have hx := hd.unique hs
    rw [neg_mul,neg_inj] at hx
    have hp := mul_left_cancel₀ Complex.I_ne_zero hx
    rw [← inner_conj_symm,← hp,inner_conj_symm]
  rw [← LinearPMap.isSelfAdjoint_def.mp V.self_adjoint, LinearPMap.mem_graph_iff]
  have hu : u ∈ V.generator.adjoint.domain :=
    LinearPMap.mem_adjoint_domain_of_exists u ⟨y,he⟩
  exact ⟨⟨u,hu⟩,rfl,LinearPMap.adjoint_apply_eq V.dense _ he⟩

namespace Last.Data
variable (d : Data E) {v : H4} {u y : E}

def multiplier (hf : MemLp (frequency v) 2 (d.J.diagonal u)) : E :=
  (d.laws.law u).W (hf.toLp (frequency v))

theorem weak_derivative (hf : MemLp (frequency v) 2 (d.J.diagonal u)) (z : E) :
    HasDerivAt (fun t : ℝ => ⟪z,d.M.shift (t • v) u⟫_ℂ)
      (Complex.I * ⟪z,d.multiplier hf⟫_ℂ) 0 := by
  let h := d.laws.law u
  let f := hf.toLp _
  let g := fun p => conj (h.cross z p)
  have he : (fun p => ⟪h.cross z p,f p⟫_ℂ) =ᵐ[d.J.diagonal u]
      fun p => g p * frequency v p := by
    filter_upwards [hf.coeFn_toLp] with p hp
    dsimp only [g,f]
    rw [RCLike.inner_apply,hp,mul_comm]
  have hi := (L2.integrable_inner (𝕜 := ℂ) (h.cross z) f).congr he
  have hh : (∫ p, g p * frequency v p ∂(d.J.diagonal u)) = ⟪z,d.multiplier hf⟫_ℂ := by
    rw [← integral_congr_ae he]
    erw [← L2.inner_def (𝕜 := ℂ) (h.cross z) f,Law.cross]
    exact ContinuousLinearMap.adjoint_inner_left h.W.toContinuousLinearMap f z
  have hd := derivative_transform v (h.cross_reversed_int z) hi
  rw [← hh]
  simpa only [h.cross_reversed] using! hd

theorem moment_graph (hf : MemLp (frequency v) 2 (d.J.diagonal u)) :
    (u,d.multiplier hf) ∈ (d.generator v).graph :=
  ((d.along v).weak_graph _ _).mpr fun z => d.weak_derivative hf z

theorem domain_iff (v : H4) (u : E) : u ∈ (d.generator v).domain ↔
    MemLp (frequency v) 2 (d.J.diagonal u) := by
  rw [LinearPMap.mem_domain_iff]
  exact ⟨fun ⟨_,h⟩ => d.finite_moment h,fun h => ⟨_,d.moment_graph h⟩⟩

theorem graph_multiplier (hy : (u,y) ∈ (d.generator v).graph) :
    y = d.multiplier (d.finite_moment hy) := by
  have he := (d.generator_graph v u _).mp (d.moment_graph (d.finite_moment hy))
  exact smul_right_injective E Complex.I_ne_zero (((d.generator_graph v u y).mp hy).unique he)

theorem expectation (hy : (u,y) ∈ (d.generator v).graph) :
    ⟪u,y⟫_ℂ = ∫ p, frequency v p ∂(d.J.diagonal u) := by
  have hi := (d.finite_moment hy).integrable (by norm_num)
  have he := d.graph_cut MeasurableSet.univ hy hi.integrableOn
  erw [← Law.cross_set, Law.cut_univ,Measure.restrict_univ] at he
  · exact he
  · exact MeasurableSet.univ

theorem covariance_integral {w : H4} {z : E}
    (hy : (u,y) ∈ (d.generator v).graph) (hz : (u,z) ∈ (d.generator w).graph) :
    ⟪y,z⟫_ℂ = ∫ p, frequency v p * frequency w p ∂(d.J.diagonal u) := by
  rw [d.graph_multiplier hy,d.graph_multiplier hz,multiplier,multiplier,
    LinearIsometry.inner_map_map,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(d.finite_moment hy).coeFn_toLp,(d.finite_moment hz).coeFn_toLp] with p hp hq
  erw [RCLike.inner_apply,hp,hq,frequency,Complex.conj_ofReal,mul_comm]
  rfl

theorem norm_squared (hy : (u,y) ∈ (d.generator v).graph) :
    ‖y‖^2 = ∫ p, ‖frequency v p‖^2 ∂(d.J.diagonal u) := by
  have he : ⟪y,y⟫_ℂ = ∫ p, ⟪frequency v p,frequency v p⟫_ℂ ∂(d.J.diagonal u) := by
    rw [d.graph_multiplier hy,multiplier,LinearIsometry.inner_map_map,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(d.finite_moment hy).coeFn_toLp] with p hp
    exact congrArg (fun z : ℂ => ⟪z,z⟫_ℂ) hp
  simp only [inner_self_eq_norm_sq_to_K,← RCLike.ofReal_pow,integral_ofReal,
    RCLike.ofReal_inj] at he
  exact he

end Last.Data
end TensorWightman.QFT
