module

public import TensorWightman.WindowVectors

@[expose] public section

/-!
# From sample vectors to continuous vector-valued distributions

The closure of the span of the prescribed pairs is the graph of
a continuous linear map on all tests. This uses completeness only
for the target space and works separately for each label word.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.EuclideanStates
open Profile Tube JointVacuum
open Lists (Cut)

variable {n m l : ℕ} {V : Window n} {W : Window m}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {u : V.Nodes → E} {v : W.Nodes → E}

def Window.closedGraph (V : Window n) (u : V.Nodes → E) :=
  (V.graph u).topologicalClosure

theorem Window.inner_closed (C : Cut n m l) {T : Functional l} (ht : Conserved T)
    (h : ∀ a b, ⟪u a,v b⟫_ℂ = T (cross C (V.test a) (W.test b)))
    {p : JointTest n × E} {q : JointTest m × E}
    (hp : p ∈ V.closedGraph u) (hq : q ∈ W.closedGraph v) :
    ⟪p.2,q.2⟫_ℂ = T (cross C p.1 q.1) := by
  obtain ⟨a,ha,ha'⟩ := mem_closure_iff_seq_limit.mp
    (show p ∈ closure (V.graph u : Set _) from hp)
  obtain ⟨b,hb,hb'⟩ := mem_closure_iff_seq_limit.mp
    (show q ∈ closure (W.graph v : Set _) from hq)
  refine tendsto_nhds_unique ((ha'.snd_nhds.inner hb'.snd_nhds).congr' ?_)
    (((T.continuous.comp (cross_continuous C)).tendsto (p.1,q.1)).comp
      (ha'.fst_nhds.prodMk_nhds hb'.fst_nhds))
  exact Eventually.of_forall fun k => Window.inner_graph C ht h (ha k) (hb k)

variable {T : Functional l} {C : Cut n n l}

theorem Window.single_valued (ht : Conserved T)
    (h : ∀ a b, ⟪u a,u b⟫_ℂ = T (cross C (V.test a) (V.test b)))
    {F : JointTest n} {x y : E}
    (hx : (F,x) ∈ V.closedGraph u) (hy : (F,y) ∈ V.closedGraph u) : x = y := by
  have hp : ((0:JointTest n),x-y) ∈ V.closedGraph u := by
    simpa using! (V.closedGraph u).sub_mem hx hy
  have he := Window.inner_closed C ht h hp hp
  change ⟪x-y,x-y⟫_ℂ = T (crossRight C 0 0) at he
  rw [map_zero,map_zero] at he
  exact sub_eq_zero.mp (inner_self_eq_zero.mp he)

lemma continuous_vectors (A : JointTest n →ₗ[ℂ] E)
    (h : ∀ F, ⟪A F,A F⟫_ℂ = T (cross C F F)) : Continuous A := by
  apply continuous_of_continuousAt_zero A
  rw [ContinuousAt,map_zero,tendsto_zero_iff_norm_tendsto_zero]
  have hh : Continuous (fun F => Real.sqrt (T (cross C F F)).re) :=
    (Complex.continuous_re.comp (T.continuous.comp ((cross_continuous C).comp
      (continuous_id.prodMk continuous_id)))).sqrt
  have he (F : JointTest n) : Real.sqrt (T (cross C F F)).re = ‖A F‖ := by
    rw [← h]
    exact (congrArg Real.sqrt (inner_self_eq_norm_sq (𝕜 := ℂ) (A F))).trans
      (Real.sqrt_sq (norm_nonneg _))
  simpa only [he,map_zero,norm_zero] using! hh.tendsto 0

variable [CompleteSpace E]

theorem Window.complete (ht : Conserved T)
    (h : ∀ a b, ⟪u a,u b⟫_ℂ = T (cross C (V.test a) (V.test b))) (F : JointTest n) :
    ∃ x, (F,x) ∈ V.closedGraph u := by
  obtain ⟨s,hs,hs'⟩ := V.approximate u F
  let v := fun i => (s i).2
  have hk : Reflection.KernelLimit v (T (cross C F F)) := by
    unfold Reflection.KernelLimit
    rw [← prod_atTop_atTop_eq]
    have hc := (T.continuous.comp (cross_continuous C)).tendsto (F,F)
    refine (hc.comp ((hs'.comp tendsto_fst).prodMk_nhds (hs'.comp tendsto_snd))).congr' ?_
    exact Eventually.of_forall fun p => (Window.inner_graph C ht h (hs p.1) (hs p.2)).symm
  exact ⟨_,mem_closure_of_tendsto (hs'.prodMk_nhds hk.tends) (Eventually.of_forall hs)⟩

theorem Window.extend (ht : Conserved T)
    (h : ∀ a b, ⟪u a,u b⟫_ℂ = T (cross C (V.test a) (V.test b))) :
    ∃! A : JointTest n →L[ℂ] E, ∀ F, (F,A F) ∈ V.closedGraph u := by
  choose f hf using Window.complete ht h
  let A : JointTest n →ₗ[ℂ] E := {
    toFun := f
    map_add' := fun F G => Window.single_valued ht h (hf _) ((V.closedGraph u).add_mem (hf F) (hf G))
    map_smul' := fun c F => Window.single_valued ht h (hf _) ((V.closedGraph u).smul_mem c (hf F)) }
  have hc := continuous_vectors A (C := C) (T := T)
    (fun F => Window.inner_closed C ht h (hf F) (hf F))
  exact ⟨⟨A,hc⟩,hf,fun _ he => ContinuousLinearMap.ext fun F =>
    Window.single_valued ht h (he F) (hf F)⟩

end TensorWightman.QFT.EuclideanStates
