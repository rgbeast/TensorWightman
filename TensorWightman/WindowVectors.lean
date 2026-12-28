module

public import TensorWightman.WindowDensity

@[expose] public section

/-!
# Extending prescribed Euclidean vectors by linear combinations

The span lives in a product of Schwartz space and a Hilbert space.
Its projection is dense. Pairings of its second coordinates are
determined by the first coordinates whenever they agree on samples.
No continuity of a map assigning vectors to tests is assumed.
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

def Window.pairs (V : Window n) (u : V.Nodes → E) : Set (JointTest n × E) :=
  {p | (Silent p.1 ∧ p.2 = 0) ∨ ∃ q, p = (V.test q,u q)}

def Window.graph (V : Window n) (u : V.Nodes → E) :=
  Submodule.span ℂ (V.pairs u)

theorem Window.approximate (V : Window n) (u : V.Nodes → E) (F : JointTest n) :
    ∃ s : ℕ → JointTest n × E, (∀ k, s k ∈ V.graph u) ∧
      Tendsto (fun k => (s k).1) atTop (𝓝 F) := by
  let L := LinearMap.fst ℂ (JointTest n) E
  have hv : Submodule.span ℂ V.generators ≤ (V.graph u).map L := by
    apply Submodule.span_le.mpr
    intro f hf
    rcases hf with hz|⟨q,rfl⟩
    · exact ⟨(f,0),Submodule.subset_span (Or.inl ⟨hz,rfl⟩),rfl⟩
    exact ⟨(_,u q),Submodule.subset_span (Or.inr ⟨q,rfl⟩),rfl⟩
  obtain ⟨t,ht,h⟩ := mem_closure_iff_seq_limit.mp (V.dense F)
  choose s hs he using fun k => hv (ht k)
  exact ⟨s,hs,by rwa [show (fun k => (s k).1) = t from funext he]⟩

lemma right_span (T : Functional l) (C : Cut n m l) (p : JointTest n × E)
    (h : ∀ q ∈ W.pairs v, ⟪p.2,q.2⟫_ℂ = T (cross C p.1 q.1))
    {q : JointTest m × E} (hq : q ∈ W.graph v) :
    ⟪p.2,q.2⟫_ℂ = T (cross C p.1 q.1) := by
  let B := T.comp (crossRight C p.1)
  change ⟪p.2,q.2⟫_ℂ = B q.1
  apply TensorWightman.span_induction (p := fun b => ⟪p.2,b.2⟫_ℂ = B b.1) hq h
  · simp
  · intro a b ha hb
    simp only [Prod.snd_add,Prod.fst_add,inner_add_right,ha,hb,map_add]
  intro c a ha
  simp only [Prod.smul_snd,Prod.smul_fst,inner_smul_right,ha,_root_.map_smul,smul_eq_mul]

theorem Window.inner_graph (C : Cut n m l) {T : Functional l} (ht : Conserved T)
    (h : ∀ a b, ⟪u a,v b⟫_ℂ = T (cross C (V.test a) (W.test b)))
    {p : JointTest n × E} {q : JointTest m × E}
    (hp : p ∈ V.graph u) (hq : q ∈ W.graph v) :
    ⟪p.2,q.2⟫_ℂ = T (cross C p.1 q.1) := by
  let B := T.comp (crossLeft C q.1)
  change ⟪p.2,q.2⟫_ℂ = B p.1
  apply TensorWightman.span_induction (p := fun a => ⟪a.2,q.2⟫_ℂ = B a.1) hp
  · intro a ha
    apply right_span T C a _ hq
    intro b hb
    rcases ha with ⟨hz,h0⟩|⟨i,rfl⟩
    · rw [ht.cross_zero C (Or.inl hz),h0,inner_zero_left]
    rcases hb with ⟨hz,h0⟩|⟨j,rfl⟩
    · rw [ht.cross_zero C (Or.inr hz),h0,inner_zero_right]
    exact h i j
  · simp
  · intro a b ha hb
    simp only [Prod.snd_add,Prod.fst_add,inner_add_left,ha,hb,map_add]
  intro c a ha
  simp only [Prod.smul_snd,Prod.smul_fst,inner_smul_left,ha,map_smulₛₗ,smul_eq_mul]

end TensorWightman.QFT.EuclideanStates
