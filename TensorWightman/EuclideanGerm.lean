module

public import TensorWightman.JointBoundary

@[expose] public section

/-!
# Injectivity from a Euclidean germ

Each tempered distribution with the forward spectral condition is
determined by its ordered Euclidean values on an arbitrarily small
open region of the positive-time chamber. Analytic continuation along
complex lines identifies the regularizations. Their distributional
limits recover the original functional on every joint test.
-/

noncomputable section
open MeasureTheory Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.JointVacuum
open Profile Tube Multi

variable {n : ℕ} {T U : Functional n}

/-- Positive first time and strictly increasing subsequent times. -/
def chamber (n : ℕ) := {x : Points n | delta n x ∈ Tube.positive n}

lemma chamber_open (n : ℕ) : IsOpen (chamber n) :=
  (positive_open n).preimage (delta n).continuous

lemma chamber_nonempty (n : ℕ) : (chamber n).Nonempty :=
  ⟨base 1 0,base_positive zero_lt_one _⟩

lemma chamber_injective {x : Points n} (hx : x ∈ chamber n) : Injective x :=
  fun _ _ he => (jump_ordered hx).injective (congrArg Prod.fst he)

lemma chamber_convex (n : ℕ) : Convex ℝ (chamber n) := by
  have hp : Convex ℝ (Tube.positive n) := by
    intro x hx y hy a b ha hb hab i
    change 0 < a * (x i).1 + b * (y i).1
    rcases ha.eq_or_lt with he | he
    · have hb' : 0 < b := by linarith
      exact add_pos_of_nonneg_of_pos (mul_nonneg ha (hx i).le) (mul_pos hb' (hy i))
    · exact add_pos_of_pos_of_nonneg (mul_pos he (hx i)) (mul_nonneg hb (hy i).le)
  exact hp.linear_preimage (delta n).toLinearMap

def euclidean (T : Functional n) (x : Points n) : ℂ :=
  QFT.value (relative T) (delta n x)

theorem euclidean_analytic (T : Functional n) :
    AnalyticOnNhd ℝ (euclidean T) (chamber n) :=
  fun x hx => (Pair.ordered_analytic (relative T) _ hx).comp ((delta n).analyticAt x)

theorem propagate_germ {x : Points n} (hx : x ∈ chamber n)
    (he : euclidean T =ᶠ[𝓝 x] euclidean U) : EqOn (euclidean T) (euclidean U) (chamber n) :=
  (euclidean_analytic T).eqOn_of_preconnected_of_eventuallyEq (euclidean_analytic U)
    (chamber_convex n).isPreconnected hx he

theorem regularized_eq (he : EqOn (euclidean T) (euclidean U) (chamber n))
    {s : ℝ} (hs : 0 < s) (x : Positions n) : regularized T s x = regularized U s x := by
  let y := realPoints n x
  have hb : base s y ∈ chamber n := base_positive hs y
  have hh : ∀ᶠ t : ℝ in 𝓝 0, base s y + t • times n y ∈ chamber n := by
    have hc : Continuous (fun t : ℝ => base s y + t • times n y) :=
      continuous_const.add (continuous_id.smul continuous_const)
    exact hc.continuousAt.eventually ((chamber_open n).eventually_mem (by simpa using! hb))
  apply transfer_real (base_positive hs y) (base_positive hs y) (strict_base hs y) (strict_base hs y)
  filter_upwards [hh] with t ht
  have hm := he ht
  simpa only [euclidean,map_add,_root_.map_smul] using! hm

theorem euclidean_injective (ht : TailSupport T) (hu : TailSupport U)
    (he : EqOn (euclidean T) (euclidean U) (chamber n)) : T = U := by
  apply ContinuousLinearMap.ext
  intro F
  refine tendsto_nhds_unique ((joint_boundary ht F).congr' ?_) (joint_boundary hu F)
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact integral_congr_ae (ae_of_all _ fun x =>
    congrArg (fun z => F x * z) (regularized_eq he hs x))

theorem germ_injective (ht : TailSupport T) (hu : TailSupport U) {x : Points n}
    (hx : x ∈ chamber n) (he : euclidean T =ᶠ[𝓝 x] euclidean U) : T = U :=
  euclidean_injective ht hu (propagate_germ hx he)

theorem open_injective (ht : TailSupport T) (hu : TailSupport U)
    {V : Set (Points n)} (hv : IsOpen V) (hn : (V ∩ chamber n).Nonempty)
    (he : EqOn (euclidean T) (euclidean U) (V ∩ chamber n)) : T = U := by
  obtain ⟨x,hx,hc⟩ := hn
  exact germ_injective ht hu hc
    (Filter.eventually_of_mem ((hv.inter (chamber_open n)).mem_nhds ⟨hx,hc⟩) he)

end TensorWightman.QFT.JointVacuum
