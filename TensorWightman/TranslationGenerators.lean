module

public import TensorWightman.Stone
public import TensorWightman.SpectralCovariance

@[expose] public section

/-!
# The self-adjoint generators of all translations

The scalar spectral identity already ensures strong continuity for
each translation orbit. The construction works for every direction,
including spacelike and null vectors. Conjugation transports the
whole graph of the generator in a direction to the transformed one.
-/

noncomputable section
open MeasureTheory Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.Last
open Profile Bochner

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem continuous_charFun (μ : Measure H4) [IsFiniteMeasure μ] : Continuous (charFun μ) := by
  change Continuous (fun x => ∫ p, wave x p ∂μ)
  refine continuous_of_dominated (F := wave) (bound := fun _ => 1)
    (fun x => (wave_fixed x).aestronglyMeasurable)
    (fun x => ae_of_all μ fun p => (wave_norm x p).le) (integrable_const _) ?_
  filter_upwards with p
  unfold wave
  exact Continuous.cexp ((Complex.continuous_ofReal.comp
    ((continuous_const (y := p)).inner continuous_id)).mul continuous_const)

variable [CompleteSpace E]

namespace Data
variable (d : Data E)

/-- Strong continuity requires no topology on labels. -/
theorem regular (u : E) : Regular d.M u := by
  apply regular_at_zero
  have he : (fun x => ⟪u,d.M.shift x u⟫_ℂ) = charFun (d.J.diagonal u) :=
    funext fun x => (d.spectralRepresentation u x).symm
  rw [he]
  exact (continuous_charFun _).continuousAt

def along (v : H4) : UnitaryLine E where
  U t := d.M.shift (t • v)
  zero u := by simp only [zero_smul,d.M.shift_zero]
  add s t u := by simp only [add_smul,d.M.shift_add]
  isometry t x y := d.M.action.inner _ _ _
  continuous u := (d.regular u).comp (continuous_id.smul continuous_const)

def generator (v : H4) : E →ₗ.[ℂ] E := (d.along v).generator

theorem generator_graph (v : H4) (x y : E) : (x,y) ∈ (d.generator v).graph ↔
    HasDerivAt (fun t : ℝ => d.M.shift (t • v) x) (Complex.I • y) 0 :=
  (d.along v).graph_iff x y

theorem self_adjoint (v : H4) : IsSelfAdjoint (d.generator v) :=
  (d.along v).self_adjoint

theorem generator_vacuum (v : H4) : (d.o.Ω,0) ∈ (d.generator v).graph := by
  rw [d.generator_graph]
  simp only [Motion.shift,d.vacuumInvariant,smul_zero]
  exact hasDerivAt_const _ _

theorem generator_covariant (g : d.M.G) (v : H4) (x y : E) :
    (x,y) ∈ (d.generator v).graph ↔
    (d.M.onStates g x,d.M.onStates g y) ∈
      (d.generator ((d.M.coordinates g).1.val.val v)).graph := by
  let U := d.M.onStates g
  let T := U.restrictScalars ℝ
  rw [d.generator_graph,d.generator_graph]
  simp_rw [← _root_.map_smul (d.M.coordinates g).1.val.val,d.M.shift_covariance,
    ← _root_.map_smul (d.M.onStates g)]
  let A := (ContinuousLinearMap.adjoint U).restrictScalars ℝ
  have ha (z : E) : A (T z) = z := by
    apply ext_inner_right ℂ
    intro w
    change ⟪ContinuousLinearMap.adjoint U (U z),w⟫_ℂ = _
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact d.M.action.inner g z w
  refine ⟨fun h => T.hasFDerivAt.comp_hasDerivAt 0 h,fun h => ?_⟩
  have hd := A.hasFDerivAt.comp_hasDerivAt 0 h
  change HasDerivAt (fun t : ℝ => A (T (d.M.shift (t • v) x))) (A (T (Complex.I • y))) 0 at hd
  simpa only [ha] using! hd

def timeAxis := pos (1,0)

def hamiltonian : E →ₗ.[ℂ] E := d.generator timeAxis

lemma axis_scale (t : ℝ) : t • timeAxis = pos (t,0) := by
  rw [timeAxis,← _root_.map_smul,Prod.smul_mk,smul_zero,smul_eq_mul,mul_one]

theorem generates : Wightman.Generates d d.hamiltonian := by
  intro u v
  rw [hamiltonian,d.generator_graph]
  simp only [axis_scale]
  rfl

theorem generator_unique {H : E →ₗ.[ℂ] E} (h : Wightman.Generates d H) :
    H = d.hamiltonian := by
  apply le_antisymm <;> apply LinearPMap.le_of_le_graph
  · rintro ⟨u,v⟩ huv
    exact (d.generates _ _).mpr ((h u v).mp huv)
  · rintro ⟨u,v⟩ huv
    exact (h u v).mpr ((d.generates _ _).mp huv)

theorem hamiltonian_unique :
    ∃! H : E →ₗ.[ℂ] E, Wightman.Generates d H ∧ IsSelfAdjoint H :=
  ⟨d.hamiltonian,⟨d.generates,d.self_adjoint _⟩,fun _ h => d.generator_unique h.1⟩

end Data
end TensorWightman.QFT.Last
