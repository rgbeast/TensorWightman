module

public import TensorWightman.EuclideanCore
public import TensorWightman.EuclideanGap

@[expose] public section

/-!
# The energy columns from rational samples alone

Take forward differences of time step `1/(k+1)` in a fixed sample
window. For finitely many initial steps the shifted point may fall
outside the window and is then replaced by the original point.
The limit in the reflection Hilbert space uses only the input Gram
matrix and the rational coordinates of its rows.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT
open Profile Tube Multi JointVacuum EuclideanStates
open ComponentData (RationalPoints embed)
open Fields (Index basis)

namespace EuclideanStates

def stepSize (k : ℕ) : ℚ := 1 / ((k : ℚ) + 1)

theorem steps : Tendsto (fun k => (stepSize k : ℝ)) atTop (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · simpa [stepSize] using! (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  · apply Eventually.of_forall
    intro k
    rw [mem_Ioi,stepSize]
    positivity

def nextPoint {n : ℕ} (q : RationalPoints n) (k : ℕ) : RationalPoints n :=
  fun i => ((q i).1 + stepSize k,(q i).2)

lemma next_embed {n : ℕ} (q : RationalPoints n) (k : ℕ) :
    embed (nextPoint q k) = advance (stepSize k : ℝ) (embed q) :=
  by funext i; simp [nextPoint,embed,advance]

variable {J : Type} {V : Windows J}

open Classical in
def nextSample (i : Sample V) (k : ℕ) : Sample V :=
  if h : embed (nextPoint i.2.2.val k) ∈ (V i.2.1).region then
    ⟨i.1,i.2.1,_,h⟩ else i

lemma eventually_inside (i : Sample V) :
    ∀ᶠ k in atTop, embed (nextPoint i.2.2.val k) ∈ (V i.2.1).region := by
  let x := embed i.2.2.val
  have hc : Continuous (fun s => advance s x) := by unfold advance; fun_prop
  have ht := (hc.tendsto 0).comp (tendsto_nhdsWithin_iff.mp steps).1
  rw [advance_zero] at ht
  filter_upwards [ht.eventually ((V i.2.1).isOpen.eventually_mem i.2.2.property)] with k hk
  rw [next_embed]
  exact hk

theorem eventually_shift {Tag : Type} {r : Tag → ℕ} {V : Windows (Index r)} (i : Sample V) :
    ∀ᶠ k in atTop, configuration (nextSample i k) =
      Multi.translate ((stepSize k : ℝ),0) (configuration i) := by
  filter_upwards [eventually_inside i] with k hk
  rw [nextSample,dite_eq_left hk,configuration,configuration,Multi.translate,change_pack]
  dsimp only
  rw [next_embed]
  rfl

namespace ReflectionData
variable (P : ReflectionData (Sample V))

def difference (i : Sample V) (k : ℕ) : P.Hilbert :=
  (stepSize k : ℝ)⁻¹ • (P.vector i - P.vector (nextSample i k))

/-- A candidate energy column. Convergence is proved below for data
coming from the component Wightman axioms. -/
def column (i : Sample V) : P.Hilbert := limUnder atTop (P.difference i)

/-- A candidate generator graph defined solely by local Gram data. -/
def energyGraph : Submodule ℂ (P.Hilbert × P.Hilbert) :=
  (Submodule.span ℂ (range fun i => (P.vector i,P.column i))).topologicalClosure

end ReflectionData
end EuclideanStates

namespace ComponentData.WightmanAxioms
variable {Tag : Type} {r : Tag → ℕ} {D : Kernels r} (h : WightmanAxioms D)
    (V : Windows (Index r))

theorem difference_tends (i : Sample V) :
    Tendsto ((h.sampled V).difference i) atTop
      (𝓝 ((h.sampledUnitary V).symm (h.energyVector V i))) := by
  let d := h.reconstruct.data
  let u := h.osVector (configuration i)
  let a (t : ℝ) := d.heat t u
  have he : (u,h.energyVector V i) ∈ d.hamiltonian.graph :=
    d.hamiltonian.mem_graph ⟨u,h.sampled_domain V i⟩
  have ht := (d.heat_generator _ _).mp he
  rw [hasDerivWithinAt_iff_tendsto_slope,
    show (Ici (0 : ℝ) \ {0}) = Ioi 0 by ext t; simp [lt_iff_le_and_ne,ne_comm]] at ht
  have ht' : Tendsto (fun k => -(slope a 0 (stepSize k : ℝ))) atTop
      (𝓝 (h.energyVector V i)) := by simpa only [neg_neg] using! (ht.comp steps).neg
  refine ((h.sampledUnitary V).symm.continuous.continuousAt.tendsto.comp ht').congr' ?_
  filter_upwards [eventually_shift i,(tendsto_nhdsWithin_iff.mp steps).2] with k hk hp
  apply (h.sampledUnitary V).injective
  change h.sampledUnitary V ((h.sampledUnitary V).symm _) =
    h.sampledUnitary V ((h.sampled V).difference i k)
  rw [LinearIsometryEquiv.apply_symm_apply,ReflectionData.difference,
    ← Complex.coe_smul,map_smul,map_sub,h.sampled_vector,h.sampled_vector,hk,
    h.os_time (upper i) (le_of_lt hp)]
  dsimp only
  rw [slope_def_module,sub_zero,← Complex.coe_smul]
  dsimp only [a,u,d]
  rw [h.reconstruct.data.heat_identity]
  rw [← smul_neg,neg_sub]

theorem column_eq (i : Sample V) :
    h.sampledUnitary V ((h.sampled V).column i) = h.energyVector V i := by
  rw [ReflectionData.column,(h.difference_tends V i).limUnder_eq,LinearIsometryEquiv.apply_symm_apply]

theorem column_converges (i : Sample V) :
    Tendsto ((h.sampled V).difference i) atTop (𝓝 ((h.sampled V).column i)) := by
  rw [ReflectionData.column,(h.difference_tends V i).limUnder_eq]
  exact h.difference_tends V i

end ComponentData.WightmanAxioms
end TensorWightman.QFT
