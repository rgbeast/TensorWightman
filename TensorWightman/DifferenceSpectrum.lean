module

public import TensorWightman.VacuumSlice

@[expose] public section

/-!
# Spectral support in successive differences

Use the zero-total slice of the joint Fourier transform in suffix
coordinates. A continuous right inverse gives a unique reduced
functional. The spacetime formula is proved separately.
-/

noncomputable section
open Set Function Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.JointVacuum
open Profile Tube Multi
open Wightman.System (prepend heat_zero zero_future)

variable {n : ℕ} {T : Functional (n+1)} {w : Functional n}

def zeroTotal (n : ℕ) (p : Points n) : Points (n+1) :=
  (Lists.gaps _).symm (prepend 0 p)

lemma zeroTotal_continuous (n : ℕ) : Continuous (zeroTotal n) :=
  (Lists.gaps _).symm.continuous.comp ((Lists.split n).symm.continuous.comp
    (continuous_const.prodMk continuous_id))

lemma sums_zeroTotal (p : Points n) : Lists.sums (zeroTotal n p) = prepend 0 p :=
  (Lists.gaps _).apply_symm_apply _

lemma sum_zeroTotal (p : Points n) : ∑ i, zeroTotal n p i = 0 := by
  rw [← Lists.sums_zero,sums_zeroTotal]
  rfl

lemma zeroTotal_conserved {p : Points n} (hp : p ∈ causal n) :
    zeroTotal n p ∈ conservedCone (n+1) := by
  refine ⟨sum_zeroTotal _,?_⟩
  rw [sums_zeroTotal]
  intro i
  cases i using Fin.cases with
  | zero => exact zero_future
  | succ j => exact hp j

def restrictMomentum (n : ℕ) : RawTest (n+1) →L[ℂ] RawTest n :=
  (Tests.atSlice 0).comp ((Lists.peel n).comp (Lists.push (n+1)))

lemma restrict_apply (F : RawTest (n+1)) (p : Points n) :
    restrictMomentum n F p = F (zeroTotal n p) := rfl

def reduce (n : ℕ) : JointTest (n+1) →L[ℂ] JointTest n :=
  (toPosition n).toContinuousLinearMap.comp
    ((restrictMomentum n).comp (toMomentum (n+1)).toContinuousLinearMap)

def liftDifferences (n : ℕ) : JointTest n →L[ℂ] JointTest (n+1) :=
  (toPosition (n+1)).toContinuousLinearMap.comp ((Lists.pull (n+1)).comp
    ((Lists.pack n).comp ((Tests.tensorRight heat).comp (toMomentum n).toContinuousLinearMap)))

def reduced (T : Functional (n+1)) : Functional n := T.comp (liftDifferences n)

theorem reduce_momentum (F : JointTest (n+1)) :
    toMomentum n (reduce n F) = restrictMomentum n (toMomentum (n+1) F) :=
  momentum_position _

theorem reduce_position (F : RawTest (n+1)) :
    reduce n (toPosition (n+1) F) = toPosition n (restrictMomentum n F) := by
  change toPosition n (restrictMomentum n (toMomentum _ (toPosition _ F))) = _
  rw [momentum_position]

theorem reduce_lift (F : JointTest n) : reduce n (liftDifferences n F) = F := by
  let G := Tests.tensor heat (toMomentum n F)
  change reduce n (toPosition (n+1) (Lists.pull _ (Lists.pack _ G))) = _
  rw [reduce_position]
  have e : restrictMomentum n (Lists.pull _ (Lists.pack _ G)) = toMomentum n F := by
    change Tests.atSlice 0 (Lists.peel n (Lists.push _ (Lists.pull _ (Lists.pack _ G)))) = _
    rw [Lists.push_pull,Lists.peel_pack]
    apply SchwartzMap.ext
    intro p
    change heat 0 * toMomentum n F p = _
    rw [heat_zero,one_mul]
  rw [e,position_momentum]

lemma reduce_translate (a : H4) (F : JointTest (n+1)) :
    reduce n (translate (n+1) a F) = reduce n F := by
  apply (toMomentum n).injective
  rw [reduce_momentum,reduce_momentum,translate_momentum]
  apply SchwartzMap.ext
  intro p
  rw [restrict_apply,restrict_apply,oscillate_apply,total_apply,sum_zeroTotal,wave_character]
  simp [character,mink,Pairing.dot]

theorem ShiftInvariant.factor (h : ShiftInvariant T) (F : JointTest (n+1)) :
    T F = reduced T (reduce n F) := by
  let G := Lists.push (n+1) (toMomentum (n+1) F)
  have e : successive T G = T F := by
    rw [successive_apply]
    dsimp only [G]
    rw [Lists.pull_push,position_momentum]
  rw [← e,h.pin]
  change successive T (Wightman.System.pin n G) =
    successive T (Lists.pack n (Tests.tensor heat (toMomentum n (reduce n F))))
  rw [reduce_momentum]
  rfl

lemma reduced_unique (h : ∀ F, T F = w (reduce n F)) : reduced T = w := by
  apply ContinuousLinearMap.ext
  intro F
  change T (liftDifferences n F) = _
  rw [h,reduce_lift]

theorem shift_iff_reduced : ShiftInvariant T ↔ ∃! w : Functional n, ∀ F, T F = w (reduce n F) := by
  constructor
  · exact fun h => ⟨reduced T,h.factor,fun _ hw => (reduced_unique hw).symm⟩
  rintro ⟨w,hw,_⟩ a F
  rw [hw,hw,reduce_translate]

/-- Support of the reduced distribution in the product of closed forward cones. -/
def ConeSupport (w : Functional n) : Prop :=
  Carriers.OnCompact (causal n) (w.comp (toPosition n).toContinuousLinearMap)

lemma TailSupport.reduced_support (ht : TailSupport T) : ConeSupport (reduced T) := by
  intro F _ hz
  change successive T (Lists.pack n (Tests.tensor heat (toMomentum n (toPosition n F)))) = 0
  rw [momentum_position,← map_zero (successive T)]
  apply germ_eq ht.unlowered (causal_closed _)
  intro p hp
  have he : Continuous (Fin.tail : Points (n+1) → Points n) :=
    continuous_snd.comp (Lists.split n).continuous
  filter_upwards [(hz (Fin.tail p) (fun i => hp i.succ)).comp_tendsto (he.tendsto p)] with q hq
  change heat (q 0) * F (Fin.tail q) = 0
  exact mul_eq_zero_of_right _ hq

theorem ConeSupport.conserved (hw : ConeSupport w) (hf : ∀ F, T F = w (reduce n F)) :
    Carriers.OnCompact (conservedCone (n+1))
      (T.comp (toPosition (n+1)).toContinuousLinearMap) := by
  intro F _ hz
  change T (toPosition (n+1) F) = 0
  rw [hf,reduce_position]
  let W := w.comp (toPosition n).toContinuousLinearMap
  change W (restrictMomentum n F) = 0
  rw [← map_zero W]
  apply germ_eq hw (causal_closed _)
  intro p hp
  exact (hz _ (zeroTotal_conserved hp)).comp_tendsto ((zeroTotal_continuous n).tendsto p)

theorem ShiftInvariant.conserved_iff (h : ShiftInvariant T) :
    Carriers.OnCompact (conservedCone (n+1)) (T.comp (toPosition (n+1)).toContinuousLinearMap)
    ↔ ConeSupport (reduced T) :=
  ⟨fun ht => (tails_of_conserved ht).reduced_support,fun hw => hw.conserved h.factor⟩

end TensorWightman.QFT.JointVacuum
