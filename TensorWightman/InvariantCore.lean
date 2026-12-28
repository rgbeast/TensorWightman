module

public import TensorWightman.Stone

@[expose] public section

/-!
# Invariant cores for unitary generators

A dense invariant subspace contained in the domain of the generator
is a core. The proof works in the Banach quotient by the closed graph
of the restriction. Integrating an orbit in that quotient reduces the
claim to differentiating at zero.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate Interval

namespace TensorWightman.QFT.UnitaryLine
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (V : UnitaryLine E)

lemma orbit_rate {x y : E} (h : (x,y) ∈ V.generator.graph) (s : ℝ) :
    HasDerivAt (fun t => V.U t x) (Complex.I • V.U s y) s := by
  have hh := (V.integrated_iff x y).mp h
  have hd := ((V.primitive_derivative y s).const_smul Complex.I).const_add x
  simp_rw [hh]
  exact hd

lemma orbit_graph {x y : E} (h : (x,y) ∈ V.generator.graph) (s : ℝ) :
    (V.U s x,V.U s y) ∈ V.generator.graph := by
  rw [V.graph_iff]
  simp_rw [← V.add]
  exact HasDerivAt.comp_add_const 0 s (by rw [zero_add]; exact V.orbit_rate h s)

omit [CompleteSpace E] in
lemma primitive_cont (s : ℝ) : Continuous (fun u => V.primitive u s) := by
  suffices LipschitzWith ⟨|s|,abs_nonneg s⟩ (fun u => V.primitive u s) from this.continuous
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro u v
  change dist (V.primitive u s) (V.primitive v s) ≤ |s| * dist u v
  rw [dist_eq_norm,primitive,primitive,← intervalIntegral.integral_sub
    ((V.continuous u).intervalIntegrable _ _) ((V.continuous v).intervalIntegrable _ _),mul_comm]
  have hn (t : ℝ) : ‖V.U t (u-v)‖ = ‖u-v‖ := by
    have h := V.isometry t (u-v) (u-v)
    simp only [inner_self_eq_norm_sq_to_K,← RCLike.ofReal_pow] at h
    have he := (RCLike.ofReal_injective (K := ℂ)) h
    nlinarith [norm_nonneg (V.U t (u-v)),norm_nonneg (u-v)]
  simpa only [sub_zero] using! intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0:ℝ)) (b := s) (C := dist u v) (f := fun t => V.U t u - V.U t v)
    (fun t _ => by rw [← map_sub,hn,dist_eq_norm])

def integratedPair (x : E) (s : ℝ) : E × E :=
  (V.primitive x s,(-Complex.I) • (V.U s x - x))

lemma integrated_rate {x y : E} (h : (x,y) ∈ V.generator.graph) (s : ℝ) :
    HasDerivAt (V.integratedPair x) (V.U s x,V.U s y) s := by
  have hd := ((V.orbit_rate h s).sub_const x).const_smul (-Complex.I)
  rw [smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul] at hd
  exact (V.primitive_derivative x s).prodMk hd

theorem closed_pairs {S : Submodule ℂ E} (hd : Dense (S : Set E))
    (hs : S ≤ V.generator.domain) (hi : ∀ s, MapsTo (V.U s) (S : Set E) S)
    {P : Submodule ℂ (E × E)} (hc : IsClosed (P : Set (E × E)))
    (hp : ∀ x y, x ∈ S → (x,y) ∈ V.generator.graph → (x,y) ∈ P) :
    V.generator.graph ≤ P := by
  let : IsClosed (P : Set (E × E)) := hc
  let Q := (P.mkQ.mkContinuous 1 (fun z => by
    rw [one_mul]
    exact Submodule.Quotient.norm_mk_le P z)).restrictScalars ℝ
  have hq (z : E × E) : Q z = 0 ↔ z ∈ P := Submodule.Quotient.mk_eq_zero P
  have he (s : ℝ) (x : E) : Q (V.integratedPair x s) = 0 := by
    have han : Continuous (fun u => V.integratedPair u s) := (V.primitive_cont s).prodMk
      (continuous_const.smul ((V.U s).continuous.sub continuous_id))
    refine closure_minimal (s := (S : Set E)) (t := {u | Q (V.integratedPair u s) = 0})
      ?_ (isClosed_eq (Q.continuous.comp han) continuous_const) (hd x)
    intro u hu
    obtain ⟨v,hv⟩ := LinearPMap.mem_domain_iff.mp (hs hu)
    have hz (t : ℝ) : HasDerivAt (fun t => Q (V.integratedPair u t)) 0 t := by
      have ha := Q.hasFDerivAt.comp_hasDerivAt t (V.integrated_rate hv t)
      rw [(hq _).mpr (hp _ _ (hi t hu) (V.orbit_graph hv t))] at ha
      exact ha
    have hh := is_const_of_deriv_eq_zero (fun t => (hz t).differentiableAt)
      (fun t => (hz t).deriv) s 0
    exact hh.trans (by simp [integratedPair,primitive,V.zero]; exact map_zero Q)
  rintro ⟨x,y⟩ h
  have hf := Q.hasFDerivAt.comp_hasDerivAt 0 (V.integrated_rate h 0)
  rw [V.zero,V.zero] at hf
  exact (hq _).mp (hf.unique (by
    change HasDerivAt (fun t => Q (V.integratedPair x t)) 0 0
    simp_rw [he]
    exact hasDerivAt_const _ _))

theorem invariant_core {S : Submodule ℂ E} (hd : Dense (S : Set E))
    (hs : S ≤ V.generator.domain) (hi : ∀ s, MapsTo (V.U s) (S : Set E) S) :
    V.generator.HasCore S := by
  let T := V.generator.domRestrict S
  have ht : T.IsClosable := V.closed.isClosable.leIsClosable LinearPMap.domRestrict_le
  refine ⟨hs,LinearPMap.eq_of_eq_graph ?_⟩
  rw [← ht.graph_closure_eq_closure_graph]
  refine le_antisymm (T.graph.topologicalClosure_minimal
    (LinearPMap.le_graph_of_le LinearPMap.domRestrict_le) V.closed)
    (V.closed_pairs hd hs hi T.graph.isClosed_topologicalClosure ?_)
  intro x y hx hxy
  apply T.graph.le_topologicalClosure
  let u : T.domain := ⟨x,hx,hs hx⟩
  apply (T.mem_graph_iff).mpr
  exact ⟨u,rfl,V.generator.mem_graph_snd_inj
    (LinearPMap.le_graph_of_le LinearPMap.domRestrict_le (T.mem_graph u)) hxy rfl⟩

end TensorWightman.QFT.UnitaryLine
