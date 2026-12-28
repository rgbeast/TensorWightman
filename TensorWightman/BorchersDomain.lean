module

public import TensorWightman.PacketGraph

@[expose] public section

/-!
# The invariant domain of all joint Schwartz packets

The span of vacuum vectors created by arbitrary joint tests is a
common dense invariant domain inside the graph closures of the
operators on polynomials. This gives an action without requiring
the original domain to contain these vectors or to be complete.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT
open Profile Tube Reconstruction JointVacuum
open ComponentData (ComponentList TestPacket packetStar concatenate elementaryPacket)
open Fields (Index)
open Corr (SpaceTest)

namespace Unbounded
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {T S : E →ₗ.[ℂ] E}

/-- A pair of closable formal adjoints stays a formal pair on the closures. -/
theorem close_left (h : T.IsFormalAdjoint S) (ht : T.IsClosable) :
    T.closure.IsFormalAdjoint S := by
  intro x y
  let C := {p : E × E | ⟪p.2,(y : E)⟫_ℂ = ⟪p.1,S y⟫_ℂ}
  have hc : IsClosed C := isClosed_eq (continuous_snd.inner continuous_const)
    (continuous_fst.inner continuous_const)
  have he : (T.graph : Set (E × E)) ⊆ C := by
    intro p hp
    obtain ⟨u,rfl⟩ := T.mem_graph_iff'.mp hp
    exact h u y
  have hx := T.closure.mem_graph x
  rw [← ht.graph_closure_eq_closure_graph] at hx
  exact closure_minimal he hc hx

theorem close_pair (h : T.IsFormalAdjoint S) (ht : T.IsClosable) (hs : S.IsClosable) :
    T.closure.IsFormalAdjoint S.closure :=
  (close_left (close_left h ht).symm hs).symm

theorem closure_eq_of_between {A : E →ₗ.[ℂ] E} (ht : T.IsClosable)
    (h : T ≤ A) (k : A ≤ T.closure) : A.closure = T.closure := by
  have ha := ht.closureIsClosable.leIsClosable k
  refine le_antisymm (LinearPMap.le_of_le_graph ?_) (ha.closure_mono h)
  rw [← ha.graph_closure_eq_closure_graph]
  exact closure_minimal (LinearPMap.le_graph_of_le k) ht.closure_isClosed

end Unbounded

namespace OperatorTheory.System
variable {Tag : Type} {r : Tag → ℕ} (X : System r) {n : ℕ}

/-- The algebraic span, with no Hilbert space closure. -/
def borchers := Submodule.span ℂ (range X.packet)

lemma packet_mem (a : TestPacket r) : X.packet a ∈ X.borchers :=
  Submodule.subset_span ⟨a,rfl⟩

def state (a : TestPacket r) : X.borchers := ⟨X.packet a,X.packet_mem a⟩

theorem core_borchers : X.core ≤ X.borchers := by
  apply Submodule.span_le.mpr
  rintro _ ⟨l,rfl⟩
  rw [← X.elementary]
  exact X.packet_mem _

theorem vacuum_borchers : X.S.Ω ∈ X.borchers :=
  X.core_borchers (X.ket_mem [])

theorem borchers_dense : Dense (X.borchers : Set X.E) :=
  Dense.mono (show (X.core : Set X.E) ⊆ X.borchers from X.core_borchers) X.cyclic

theorem invariant_graph (a : TestPacket r) {x : X.E} (hx : x ∈ X.borchers) :
    ∃ y ∈ X.borchers, (x,y) ∈ (X.packetOperator a).closure.graph := by
  let P := (X.packetOperator a).closure.graph
  refine TensorWightman.span_induction (p := fun x => ∃ y ∈ X.borchers, (x,y) ∈ P)
    hx ?_ ⟨0,X.borchers.zero_mem,P.zero_mem⟩ ?_ ?_
  · rintro _ ⟨b,rfl⟩
    exact ⟨_,X.packet_mem _,X.packet_graph a b⟩
  · rintro _ _ ⟨y,hy,hy'⟩ ⟨z,hz,hz'⟩
    exact ⟨y+z,X.borchers.add_mem hy hz,P.add_mem hy' hz'⟩
  · rintro c _ ⟨y,hy,hy'⟩
    exact ⟨c • y,X.borchers.smul_mem c hy,P.smul_mem c hy'⟩

theorem action_exists (a : TestPacket r) (x : X.borchers) :
    ∃! y : X.borchers, ((x : X.E),(y : X.E)) ∈ (X.packetOperator a).closure.graph := by
  obtain ⟨y,hy,he⟩ := X.invariant_graph a x.2
  exact ⟨⟨y,hy⟩,he,fun _ hz => Subtype.ext
    ((X.packetOperator a).closure.mem_graph_snd_inj hz he rfl)⟩

def act (a : TestPacket r) : X.borchers →ₗ[ℂ] X.borchers where
  toFun x := (X.action_exists a x).exists.choose
  map_add' x y := (X.action_exists a (x+y)).unique
    (X.action_exists a (x+y)).exists.choose_spec
    ((X.packetOperator a).closure.graph.add_mem
      (X.action_exists a x).exists.choose_spec (X.action_exists a y).exists.choose_spec)
  map_smul' c x := (X.action_exists a (c • x)).unique
    (X.action_exists a (c • x)).exists.choose_spec
    ((X.packetOperator a).closure.graph.smul_mem c (X.action_exists a x).exists.choose_spec)

lemma act_graph (a : TestPacket r) (x : X.borchers) :
    ((x : X.E),(X.act a x : X.E)) ∈ (X.packetOperator a).closure.graph :=
  (X.action_exists a x).exists.choose_spec

theorem act_state (a b : TestPacket r) :
    X.act a (X.state b) = X.state (concatenate a b) :=
  (X.action_exists a (X.state b)).unique (X.act_graph _ _) (X.packet_graph _ _)

def action (a : TestPacket r) : X.E →ₗ.[ℂ] X.E :=
  ⟨X.borchers,X.borchers.subtype.comp (X.act a)⟩

theorem act_pair (a : TestPacket r) (x y : X.borchers) :
    ⟪(X.act a x : X.E),(y : X.E)⟫_ℂ = ⟪(x : X.E),(X.act (packetStar a) y : X.E)⟫_ℂ := by
  have he := Unbounded.close_pair (X.packet_formal a)
    (X.packet_closable a) (X.packet_closable (packetStar a))
  obtain ⟨u,hx,hx'⟩ := (LinearPMap.mem_graph_iff _).mp (X.act_graph a x)
  obtain ⟨v,hy,hy'⟩ := (LinearPMap.mem_graph_iff _).mp (X.act_graph (packetStar a) y)
  change (u : X.E) = (x : X.E) at hx
  change (v : X.E) = (y : X.E) at hy
  change _ = (X.act a x : X.E) at hx'
  change _ = (X.act (packetStar a) y : X.E) at hy'
  rw [← hx',← hy',← hx,← hy]
  exact he u v

theorem action_closable (a : TestPacket r) : (X.action a).IsClosable :=
  Unbounded.closable (S := X.action (packetStar a)) (X.act_pair a) X.borchers_dense

lemma extends_polynomials (a : TestPacket r) : X.packetOperator a ≤ X.action a := by
  apply LinearPMap.le_of_le_graph
  intro p hp
  obtain ⟨x,rfl⟩ := (LinearPMap.mem_graph_iff' _).mp hp
  apply (LinearPMap.mem_graph_iff _).mpr
  refine ⟨⟨x,X.core_borchers x.2⟩,rfl,?_⟩
  exact (X.packetOperator a).closure.mem_graph_snd_inj (X.act_graph _ ⟨x,X.core_borchers x.2⟩)
    (LinearPMap.le_graph_of_le (X.packetOperator a).le_closure
      ((X.packetOperator a).mem_graph x)) rfl

/-- Moving from polynomials to joint packets leaves the closed operator unchanged. -/
theorem action_closure (a : TestPacket r) :
    (X.action a).closure = (X.packetOperator a).closure := by
  refine Unbounded.closure_eq_of_between (X.packet_closable a) (X.extends_polynomials a)
    (LinearPMap.le_of_le_graph ?_)
  intro p hp
  obtain ⟨x,rfl⟩ := (LinearPMap.mem_graph_iff' _).mp hp
  exact X.act_graph a x

end OperatorTheory.System
end TensorWightman.QFT
