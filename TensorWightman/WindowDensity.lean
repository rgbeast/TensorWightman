module

public import TensorWightman.ReflectedGerm
public import TensorWightman.CountablePositive

@[expose] public section

/-!
# Local Euclidean generators modulo the spectral null space

For one word of labels the Laplace tests at rational points of any
window, together with tests vanishing near all forward suffix momenta,
span a dense subspace of the full joint Schwartz space. The null tests
are invisible on either side of every conserved spectral pairing.
-/

noncomputable section
open Set Function Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT
open Profile Tube Multi JointVacuum EuclideanStates
open Lists (Cut)
open ComponentData (RationalPoints embed sample_sequence laplaceTest)
open Wightman.System (glued positionTest)

variable {n m l : ℕ}

namespace JointVacuum

def Silent (F : JointTest n) : Prop :=
  ∀ p ∈ futureTails n, ⇑(toMomentum n F) =ᶠ[𝓝 p] (fun _ => 0)

lemma conserved_closed (n : ℕ) : IsClosed (conservedCone n) :=
  (isClosed_eq (show Continuous (fun p : Points n => ∑ i, p i) by fun_prop)
    continuous_const).inter ((causal_closed n).preimage (Lists.gaps n).continuous)

variable {T : Functional l}

def Conserved (T : Functional l) : Prop :=
  Carriers.OnCompact (conservedCone l) (T.comp (toPosition l).toContinuousLinearMap)

lemma Conserved.tails (h : Conserved T) : TailSupport T := tails_of_conserved h

theorem Conserved.cross_zero (h : Conserved T) (C : Cut n m l)
    {F : JointTest n} {G : JointTest m} (hz : Silent F ∨ Silent G) : T (cross C F G) = 0 := by
  let W := T.comp (toPosition l).toContinuousLinearMap
  rw [← position_momentum (cross C F G),cross_momentum]
  change W _ = _
  rw [← map_zero W]
  apply germ_eq h (conserved_closed _)
  intro p hp
  have hc := C.carriers hp.1 hp.2
  rcases hz with hF|hG
  · filter_upwards [(hF _ hc.1).comp_tendsto (C.pair.continuous.fst.tendsto p)] with q hq
    change toMomentum n F (C.pair q).1 = 0 at hq
    rw [Wightman.System.glued_apply,hq,map_zero,zero_mul]
    rfl
  filter_upwards [(hG _ hc.2).comp_tendsto (C.pair.continuous.snd.tendsto p)] with q hq
  change toMomentum m G (C.pair q).2 = 0 at hq
  rw [Wightman.System.glued_apply,hq,mul_zero]
  rfl

theorem ShiftInvariant.fuse (h : ShiftInvariant T) (ht : TailSupport T) (C : Cut n m l)
    {x : Points n} {y : Points m} (hx : x ∈ Tube.positive n) (hy : y ∈ Tube.positive m) :
    T (cross C (laplaceTest x) (laplaceTest y)) = T (laplaceTest (C.fuse x y)) := by
  let F := glued C (positionTest x) (positionTest y)
  let G := positionTest (C.fuse x y)
  have e : successive T (Lists.push l F) = successive T (Lists.push l G) :=
    h.zero_slice ht (fun _ hp => Wightman.System.stitch_germ C hx hy hp)
  rw [successive_apply,successive_apply,Lists.pull_push,Lists.pull_push] at e
  change T (toPosition l (glued _ _ _)) = _ at e
  rw [glued_position] at e
  exact e

end JointVacuum

namespace EuclideanStates

abbrev Window.Nodes (V : Window n) := {q : RationalPoints n // embed q ∈ V.region}

def Window.test (V : Window n) (q : V.Nodes) : JointTest n :=
  laplaceTest (delta n (embed q.val))

def Window.generators (V : Window n) : Set (JointTest n) :=
  {F | Silent F ∨ F ∈ range V.test}

theorem Window.determine (V : Window n) (T : Functional n) (ht : TailSupport T)
    (he : ∀ q, T (V.test q) = 0) : T = 0 := by
  have h0 : TailSupport (0 : Functional n) := fun _ _ _ => rfl
  obtain ⟨x,hx⟩ := V.nonempty
  apply open_injective ht h0 V.isOpen ⟨x,hx,V.inside hx⟩
  intro z hz
  obtain ⟨q,hq⟩ := sample_sequence z
  have hT := ((euclidean_analytic T z hz.2).continuousAt.tendsto).comp hq
  refine tendsto_nhds_unique (hT.congr' ?_) tendsto_const_nhds
  filter_upwards [hq.eventually (V.isOpen.eventually_mem hz.1)] with i hi
  exact he ⟨q i,hi⟩

theorem Window.dense (V : Window n) : Dense (Submodule.span ℂ V.generators : Set (JointTest n)) := by
  apply Tests.dense_of_zero
  intro T h
  apply V.determine T
  · intro F _ hz
    exact h (toPosition n F) (Or.inl (by unfold Silent; rw [momentum_position]; exact hz))
  exact fun q => h _ (Or.inr (mem_range_self q))

end EuclideanStates
end TensorWightman.QFT
