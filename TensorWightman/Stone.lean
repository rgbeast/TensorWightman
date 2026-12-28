module

public import TensorWightman.UnitaryLine

@[expose] public section

/-!
# Self-adjointness by integrated orbits

Testing the adjoint graph on interval integrals of arbitrary orbits
determines the whole orbit of every adjoint-domain vector. A strong
derivative at zero gives the reverse graph inclusion.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate Interval

namespace TensorWightman.QFT.UnitaryLine
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private def against (v : E) : E →L[ℝ] ℂ where
  toFun u := ⟪u,v⟫_ℂ
  map_add' x y := inner_add_left _ _ _
  map_smul' c x := by
    simp only [RingHom.id_apply,← Complex.coe_smul,inner_smul_left,
      Complex.conj_ofReal,smul_eq_mul]
  cont := continuous_id.inner continuous_const

variable [CompleteSpace E] (V : UnitaryLine E)

lemma primitive_move (x y : E) (s : ℝ) :
    ⟪V.primitive x (-s),y⟫_ℂ = -⟪x,V.primitive y s⟫_ℂ := by
  have ha := (against y).intervalIntegral_comp_comm
    ((V.continuous x).intervalIntegrable 0 (-s) (μ := MeasureTheory.volume))
  have hb := (innerSL ℂ x).intervalIntegral_comp_comm
    ((V.continuous y).intervalIntegrable 0 s (μ := MeasureTheory.volume))
  change (∫ t in (0:ℝ)..-s, ⟪V.U t x,y⟫_ℂ) = ⟪V.primitive x (-s),y⟫_ℂ at ha
  change (∫ t in (0:ℝ)..s, ⟪x,V.U t y⟫_ℂ) = ⟪x,V.primitive y s⟫_ℂ at hb
  rw [← ha,← hb]
  simp_rw [V.move]
  rw [intervalIntegral.integral_comp_neg (fun t => ⟪x,V.U t y⟫_ℂ),
    neg_neg,neg_zero,intervalIntegral.integral_symm]

theorem integrated_adjoint (z : V.generator.adjoint.domain) (s : ℝ) :
    V.U s z = z.val + Complex.I • V.primitive (V.generator.adjoint z) s := by
  apply ext_inner_left ℂ
  intro w
  let q : V.generator.domain := ⟨V.primitive w (-s),V.primitive_domain w (-s)⟩
  have hq : V.generator q = (-Complex.I) • (V.U (-s) w - w) :=
    V.generator.mem_graph_snd_inj (V.generator.mem_graph q) (V.primitive_mem w (-s)) rfl
  have he := (LinearPMap.adjoint_isFormalAdjoint V.dense).symm q z
  change ⟪V.generator q,z.val⟫_ℂ = ⟪V.primitive w (-s),V.generator.adjoint z⟫_ℂ at he
  rw [hq,inner_smul_left,map_neg,Complex.conj_I,neg_neg,inner_sub_left,V.move,neg_neg,
    V.primitive_move] at he
  rw [inner_add_right,inner_smul_right]
  apply mul_left_cancel₀ Complex.I_ne_zero
  rw [mul_add,← mul_assoc,Complex.I_mul_I]
  linear_combination he

lemma graph_of_integrated {u v : E} (h : ∀ s, V.U s u = u + Complex.I • V.primitive v s) :
    (u,v) ∈ V.generator.graph := by
  rw [V.graph_iff]
  simp_rw [h]
  have hd := ((V.primitive_derivative v 0).const_smul Complex.I).const_add u
  rwa [V.zero] at hd

/-- The generator of a strongly continuous unitary line is self-adjoint. -/
theorem self_adjoint : IsSelfAdjoint V.generator := by
  rw [LinearPMap.isSelfAdjoint_def]
  apply le_antisymm _ (V.symmetric.le_adjoint V.dense)
  apply LinearPMap.le_of_le_graph
  intro p hp
  obtain ⟨z,rfl⟩ := V.generator.adjoint.mem_graph_iff'.mp hp
  exact V.graph_of_integrated (V.integrated_adjoint z)

theorem integrated_iff (u v : E) :
    (u,v) ∈ V.generator.graph ↔ ∀ s, V.U s u = u + Complex.I • V.primitive v s := by
  refine ⟨fun h => ?_,V.graph_of_integrated⟩
  rw [← LinearPMap.isSelfAdjoint_def.mp V.self_adjoint] at h
  obtain ⟨z,hz,hv⟩ := V.generator.adjoint.mem_graph_iff.mp h
  change z.val = u at hz
  change V.generator.adjoint z = v at hv
  rw [← hz,← hv]
  exact V.integrated_adjoint z

theorem closed : V.generator.IsClosed := by
  have h := Unbounded.adjoint_closed V.generator V.dense
  rwa [LinearPMap.isSelfAdjoint_def.mp V.self_adjoint] at h

theorem unique : ∃! H : E →ₗ.[ℂ] E, IsSelfAdjoint H ∧
    ∀ u v, (u,v) ∈ H.graph ↔ HasDerivAt (fun t => V.U t u) (Complex.I • v) 0 := by
  refine ⟨V.generator,⟨V.self_adjoint,V.graph_iff⟩,fun H h => ?_⟩
  apply le_antisymm <;> apply LinearPMap.le_of_le_graph
  · rintro ⟨u,v⟩ huv
    exact (V.graph_iff _ _).mpr ((h.2 u v).mp huv)
  · rintro ⟨u,v⟩ huv
    exact (h.2 u v).mpr ((V.graph_iff _ _).mp huv)

end TensorWightman.QFT.UnitaryLine
