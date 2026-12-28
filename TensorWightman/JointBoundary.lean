module

public import TensorWightman.Equivalence

@[expose] public section

/-!
# The boundary value on all joint spacetime tests

Use cumulative momentum coordinates conjugate to successive differences,
with spatial indices lowered. The proof works for a single tempered
distribution in any arity. Positivity, Lorentz covariance, locality and
even conservation of total momentum are unnecessary here.
-/

noncomputable section
open MeasureTheory Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.JointVacuum
open Profile Tube Multi
open Wightman.System (lower)
open Last (pos mom)

variable {n : ℕ}

abbrev Functional (n : ℕ) := JointTest n →L[ℂ] ℂ

/-- Relative momenta, including total momentum in the first coordinate. -/
def relative (T : Functional n) : Dist n :=
  T.comp ((toPosition n).toContinuousLinearMap.comp ((Lists.pull n).comp (Wightman.System.flip n)))

def toRelative (F : JointTest n) : RawTest n :=
  Wightman.System.flip n (Lists.push n (toMomentum n F))

theorem relative_apply (T : Functional n) (G : RawTest n) :
    relative T G = T (toPosition n (Lists.pull n (Wightman.System.flip n G))) := rfl

lemma relative_step (F : JointTest n) : Wightman.System.flip n (toRelative F) =
    Lists.push n (toMomentum n F) :=
  Wightman.System.flip_flip (Lists.push n (toMomentum n F))

lemma relative_step_two (F : JointTest n) :
    Lists.pull n (Wightman.System.flip n (toRelative F)) = toMomentum n F := by
  rw [relative_step,Lists.pull_push]

lemma relative_read (T : Functional n) (F : JointTest n) :
    relative T (toRelative F) = T F := by
  rw [relative_apply,relative_step_two,position_momentum]

def futureTails (n : ℕ) : Set (Points n) := {p | Lists.sums p ∈ causal n}

def TailSupport (T : Functional n) : Prop := Carriers.OnCompact (futureTails n)
  (T.comp (toPosition n).toContinuousLinearMap)

lemma tails_of_conserved {T : Functional n} (h : Carriers.OnCompact (conservedCone n)
    (T.comp (toPosition n).toContinuousLinearMap)) : TailSupport T :=
  fun F hf hz => h F hf fun p hp => hz p hp.2

theorem relative_support {T : Functional n} (h : TailSupport T) :
    Carriers.OnCompact (Cone.cone n) (relative T) := by
  intro F hc hz
  let e := (Lists.gaps n).trans (lower n)
  refine h (Lists.pull n (Wightman.System.flip n F)) (hc.comp_homeomorph e.toHomeomorph) ?_
  intro p hp
  have he : e p ∈ causal n := fun j => Corr.down_future (hp j) 0
  exact (hz _ (causal_sub n he)).comp_tendsto (e.continuous.tendsto p)

def realPoints (n : ℕ) := onEach pos.symm n

def plane (n : ℕ) := (realWave n).comp (realPoints n).toContinuousLinearMap

lemma plane_pure (x : Positions n) (p : Points n) : (plane n x p).re = 0 := by
  rw [plane,ContinuousLinearMap.comp_apply,phase_formula]
  simp

lemma joint_phase (x : Positions n) (p : Points n) :
    plane n x (lower n (Lists.sums p)) =
      (∑ i, (⟪mom.symm (p i), x i⟫_ℝ : ℂ) * Complex.I) := by
  change realWave n (realPoints n x) (fun i => ((Lists.sums p i).1,-(Lists.sums p i).2)) = _
  rw [physical_phase,sum_by_parts,Complex.ofReal_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  have he := Last.pairing (pos.symm (x i)) (mom.symm (p i))
  rw [pos.apply_symm_apply,mom.apply_symm_apply] at he
  rw [he]
  rfl

theorem transform_relative (F : JointTest n) (p : Points n) :
    (∫ x, F x * Complex.exp (plane n x p)) = toRelative F p := by
  let q := (Lists.gaps n).symm (lower n p)
  have hq : lower n (Lists.sums q) = p :=
    (congrArg (lower n) ((Lists.gaps n).apply_symm_apply (lower n p))).trans
      ((lower n).symm_apply_apply p)
  change _ = toMomentum n F q
  rw [toMomentum_apply]
  apply integral_congr_ae
  filter_upwards with x
  have he := joint_phase x q
  rw [hq] at he
  rw [he,Complex.exp_sum]
  rfl

/-- Uniform positive regularization of the successive time differences. -/
def regularized (T : Functional n) (s : ℝ) (x : Positions n) : ℂ :=
  damped (relative T) s (realPoints n x)

lemma regularized_formula (T : Functional n) (s : ℝ) (x : Positions n) :
    regularized T s x = relative T (Residual.packet (Cone.cone n)
      (s • massClock n + plane n x)) := by
  rw [regularized,damped,ray,path_phase]
  rfl

theorem joint_boundary {T : Functional n} (h : TailSupport T) (F : JointTest n) :
    Tendsto (fun s : ℝ => ∫ x, F x * regularized T s x) (𝓝[>] 0) (𝓝 (T F)) := by
  simp_rw [regularized_formula]
  have ht := Boundary.weak_limit volume F (clock_in n) plane_pure (transform_relative F)
    (relative T) (relative_support h) (Cone.cone_closed n)
  rwa [relative_read] at ht

end TensorWightman.QFT.JointVacuum
