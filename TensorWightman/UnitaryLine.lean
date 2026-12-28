module

public import TensorWightman.Closable

@[expose] public section

/-!
# A strongly continuous unitary line and its generator

Our sign convention is `U'(0)x = i H x`. Integrating a continuous orbit
over a finite interval always produces a differentiable vector. These
vectors suffice both for density and for the adjoint-domain argument.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate Interval

namespace TensorWightman.QFT
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

structure UnitaryLine (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  U : ℝ → E →L[ℂ] E
  zero : ∀ u, U 0 u = u
  add : ∀ s t u, U (s+t) u = U s (U t u)
  isometry : ∀ t x y, ⟪U t x,U t y⟫_ℂ = ⟪x,y⟫_ℂ
  continuous : ∀ u, Continuous (fun t => U t u)

namespace UnitaryLine
variable (V : UnitaryLine E)

lemma move (t : ℝ) (x y : E) : ⟪V.U t x,y⟫_ℂ = ⟪x,V.U (-t) y⟫_ℂ := by
  have h := V.isometry t x (V.U (-t) y)
  rwa [← V.add,add_neg_cancel,V.zero] at h

def pairs : Submodule ℂ (E × E) where
  carrier := {p | HasDerivAt (fun t => V.U t p.1) (Complex.I • p.2) 0}
  zero_mem' := by
    simp only [mem_ofPred_eq,Prod.fst_zero,Prod.snd_zero,map_zero,smul_zero]
    exact hasDerivAt_const _ _
  add_mem' := by
    rintro ⟨u,v⟩ ⟨x,y⟩ hu hx
    simp only [mem_ofPred_eq,Prod.fst_add,Prod.snd_add,map_add,smul_add] at hu hx ⊢
    exact hu.add hx
  smul_mem' := by
    rintro c ⟨x,y⟩ hx
    simp only [mem_ofPred_eq,Prod.smul_fst,Prod.smul_snd,map_smul] at hx ⊢
    rw [smul_comm Complex.I]
    exact hx.const_smul c

def generator : E →ₗ.[ℂ] E := V.pairs.toLinearPMap

theorem graph : V.generator.graph = V.pairs := by
  apply Submodule.toLinearPMap_graph_eq
  rintro ⟨x,y⟩ (h : HasDerivAt (fun t => V.U t x) (Complex.I • y) 0) (hz : x = 0)
  simp only [hz,map_zero] at h
  have he : Complex.I • y = 0 := h.unique (hasDerivAt_const _ _)
  exact (smul_eq_zero.mp he).resolve_left Complex.I_ne_zero

lemma graph_iff (x y : E) :
    (x,y) ∈ V.generator.graph ↔ HasDerivAt (fun t => V.U t x) (Complex.I • y) 0 := by
  rw [V.graph]
  rfl

lemma derivative (x : V.generator.domain) :
    HasDerivAt (fun t => V.U t x) (Complex.I • V.generator x) 0 :=
  (V.graph_iff _ _).mp (V.generator.mem_graph x)

theorem symmetric : V.generator.IsFormalAdjoint V.generator := by
  intro u v
  have hd := (V.derivative u).inner ℂ (V.derivative v)
  simp_rw [V.isometry,V.zero,inner_smul_left,inner_smul_right,Complex.conj_I] at hd
  have he := hd.unique (hasDerivAt_const _ _)
  apply mul_left_cancel₀ Complex.I_ne_zero
  linear_combination -he

variable [CompleteSpace E]

/-- Oriented primitive of the orbit through a vector. -/
def primitive (u : E) (s : ℝ) := ∫ t in (0 : ℝ)..s, V.U t u

theorem primitive_derivative (u : E) (s : ℝ) :
    HasDerivAt (V.primitive u) (V.U s u) s :=
  ((V.continuous u).integral_hasStrictDerivAt 0 s).hasDerivAt

lemma primitive_shift (u : E) (s t : ℝ) :
    V.U t (V.primitive u s) = V.primitive u (t+s) - V.primitive u t := by
  unfold primitive
  rw [← (V.U t).intervalIntegral_comp_comm ((V.continuous u).intervalIntegrable _ _),
    intervalIntegral.integral_interval_sub_left ((V.continuous u).intervalIntegrable _ _)
      ((V.continuous u).intervalIntegrable _ _)]
  simp_rw [← V.add]
  rw [intervalIntegral.integral_comp_add_left (fun x => V.U x u) t,add_zero]

lemma primitive_mem (u : E) (s : ℝ) :
    (V.primitive u s,(-Complex.I) • (V.U s u - u)) ∈ V.generator.graph := by
  apply (V.graph_iff _ _).mpr
  have ht := ((V.primitive_derivative u (0+s)).comp_add_const 0 s).sub
    (V.primitive_derivative u 0)
  simp only [zero_add,V.zero] at ht
  simp_rw [V.primitive_shift,smul_smul,mul_neg,Complex.I_mul_I,neg_neg,one_smul]
  exact ht

lemma primitive_domain (u : E) (s : ℝ) : V.primitive u s ∈ V.generator.domain :=
  LinearPMap.mem_domain_iff.mpr ⟨_,V.primitive_mem u s⟩

theorem dense : Dense (V.generator.domain : Set E) := by
  have he : V.generator.domain.topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff]
    apply eq_bot_iff.mpr
    intro x hx
    have hc : (fun s => ⟪x,V.primitive x s⟫_ℂ) = fun _ => 0 := by
      funext s
      rw [← inner_conj_symm,show ⟪V.primitive x s,x⟫_ℂ = 0 from
        hx _ (V.primitive_domain x s),map_zero]
    have hd := ((innerSL ℂ x).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
      (V.primitive_derivative x 0)
    change HasDerivAt (fun s => ⟪x,V.primitive x s⟫_ℂ) ⟪x,V.U 0 x⟫_ℂ 0 at hd
    rw [hc,V.zero] at hd
    exact (Submodule.mem_bot ℂ).mpr (inner_self_eq_zero.mp (hd.unique (hasDerivAt_const _ _)))
  intro x
  change x ∈ V.generator.domain.topologicalClosure
  rw [he]
  exact Submodule.mem_top

end UnitaryLine
end TensorWightman.QFT
