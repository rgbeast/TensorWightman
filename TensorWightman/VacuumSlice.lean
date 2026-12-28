module

public import TensorWightman.EuclideanGerm

@[expose] public section

/-!
# Independence of the first Euclidean increment

A simultaneous translation acts by a character of the total momentum.
Fourier inversion gives evaluation at zero in that momentum, including
insensitivity to derivatives transverse to the zero slice. This uses
only translation invariance of a single scalar distribution. The forward
suffix condition then permits factorization of the leading Laplace test.

No cluster limit, vacuum uniqueness or Hilbert space is used here.
-/

noncomputable section
open MeasureTheory Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT
open Profile Tube Multi
open Wightman.System (modulate mod_apply flip)
open Modulation (Test)

namespace Modulation

/-- An invariant functional for all modulations evaluates at zero up to scale. -/
theorem invariant_at_zero {D : Test →L[ℂ] ℂ}
    (h : ∀ a f, D (translate a f) = D f) (g : Test) :
    D g = g 0 * D heat := by
  have he (f k : Test) : D (product f k) = k 0 * D f := by
    rw [expand,← inversion k 0,← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    dsimp only
    rw [h,show character (dual v) 0 = 1 by simp [character,mink,Pairing.dot],one_mul]
  have ht := he g heat
  rw [Wightman.System.heat_zero,one_mul,product_comm,he] at ht
  exact ht.symm

end Modulation

namespace JointVacuum
variable {n : ℕ} {T : Functional n}

/-- Invariance of a single joint functional under common real translations. -/
def ShiftInvariant (T : Functional n) : Prop :=
  ∀ a F, T (translate n a F) = T F

/-- Fourier representation in successive momentum variables before lowering
spatial indices. The first variable is the total momentum. -/
def successive (T : Functional n) : Dist n :=
  T.comp ((toPosition n).toContinuousLinearMap.comp (Lists.pull n))

lemma successive_apply (T : Functional n) (F : RawTest n) :
    successive T F = T (toPosition n (Lists.pull n F)) := rfl

lemma pull_modulate (a : H4) (F : RawTest (n+1)) :
    Lists.pull (n+1) (modulate 0 a F) =
      oscillate (total (n+1)) (Lists.pull (n+1) F) (Last.pos (dual a)) := by
  apply SchwartzMap.ext
  intro p
  rw [oscillate_apply,total_apply,wave_character,Last.pos.symm_apply_apply]
  change modulate 0 a F (Lists.sums p) =
    character (dual a) (∑ k, p k) * F (Lists.sums p)
  rw [mod_apply,Lists.sums_zero]

lemma translate_position (a : H4) (F : RawTest n) :
    toPosition n (oscillate (total n) F a) = translate n a (toPosition n F) := by
  apply (toMomentum n).injective
  rw [translate_momentum,momentum_position,momentum_position]

theorem ShiftInvariant.modulated {T : Functional (n+1)} (h : ShiftInvariant T)
    (a : H4) (F : RawTest (n+1)) :
    successive T (modulate 0 a F) = successive T F := by
  rw [successive_apply,successive_apply,pull_modulate,translate_position]
  exact h (Last.pos (dual a)) (toPosition (n+1) (Lists.pull (n+1) F))

theorem ShiftInvariant.leading {T : Functional (n+1)} (h : ShiftInvariant T)
    (G : RawTest n) (f g : Test) (he : f 0 = g 0) :
    successive T (Lists.pack n (Tests.tensor f G)) =
      successive T (Lists.pack n (Tests.tensor g G)) := by
  let L : Test →L[ℂ] ℂ := ((successive T).comp (Lists.pack n)).comp (Tests.tensorLeft G)
  have hi (a : H4) (k : Test) : L (Modulation.translate a k) = L k := by
    have hm : Lists.pack n (Tests.tensor (Modulation.translate a k) G) =
        modulate 0 a (Lists.pack n (Tests.tensor k G)) := by
      apply SchwartzMap.ext
      intro p
      change Modulation.translate a k (p 0) * G (Fin.tail p) = _
      rw [Modulation.translate_apply,mod_apply,mul_assoc]
      rfl
    exact (congrArg (successive T) hm).trans (h.modulated a _)
  change L f = L g
  rw [Modulation.invariant_at_zero hi f,Modulation.invariant_at_zero hi g,he]

/-- Pinning the first momentum to zero leaves every joint test unchanged
under a simultaneously translation invariant distribution. -/
theorem ShiftInvariant.pin {T : Functional (n+1)} (h : ShiftInvariant T)
    (F : RawTest (n+1)) :
    successive T F = successive T (Wightman.System.pin n F) := by
  have he : successive T = (successive T).comp (Wightman.System.pin n) := by
    apply Lists.ext
    intro f
    rw [ContinuousLinearMap.comp_apply,Wightman.System.elementary_pin,Lists.simple]
    exact h.leading (Lists.simple (Fin.tail f)) (f 0) (f 0 0 • heat) (by
      rw [smul_apply,Wightman.System.heat_zero,smul_eq_mul,mul_one])
  exact DFunLike.congr_fun he F

lemma TailSupport.unlowered (ht : TailSupport T) :
    Carriers.OnCompact (causal n) (successive T) := by
  intro F hc hz
  exact ht (Lists.pull _ F) (hc.comp_homeomorph (Lists.gaps n).toHomeomorph)
    (fun p hp => (hz _ hp).comp_tendsto ((Lists.gaps n).continuous.tendsto p))

lemma TailSupport.lowered (ht : TailSupport T) :
    Carriers.OnCompact (causal n) (relative T) := by
  intro F hc hz
  let e := (Lists.gaps n).trans (Wightman.System.lower n)
  refine ht (Lists.pull n (flip n F)) (hc.comp_homeomorph e.toHomeomorph) ?_
  intro p hp
  have he : e p ∈ causal n := fun j => Corr.down_future (hp j) 0
  exact (hz _ he).comp_tendsto (e.continuous.tendsto p)

theorem ShiftInvariant.zero_slice (h : ShiftInvariant T) (ht : TailSupport T)
    {F G : RawTest n} (hg : ∀ p ∈ causal n,
      (fun q => F (Wightman.System.reset q)) =ᶠ[𝓝 p] (fun q => G (Wightman.System.reset q))) :
    successive T F = successive T G := by
  cases n with
  | zero => exact germ_eq ht.unlowered (causal_closed 0) hg
  | succ n =>
    rw [h.pin F,h.pin G]
    apply germ_eq ht.unlowered (causal_closed (n+1))
    intro p hp
    filter_upwards [hg p hp] with q hq
    exact congrArg (heat (q 0) * ·) hq

theorem ShiftInvariant.first {T : Functional (n+1)}
    (h : ShiftInvariant T) (ht : TailSupport T)
    {x y : Points (n+1)} (hx : x ∈ Tube.positive (n+1)) (hy : y ∈ Tube.positive (n+1))
    (he : Fin.tail x = Fin.tail y) :
    QFT.value (relative T) x = QFT.value (relative T) y := by
  have fac (z : Points (n+1)) (hz : z ∈ Tube.positive (n+1)) :
      QFT.value (relative T) z =
        successive T (Lists.pack n (Tests.tensor (Corr.onMom (Corr.oneTest (z 0)))
          (flip n (euclideanTest (Fin.tail z))))) := by
    have hf : flip (n+1) (Wightman.System.joined z) =
        Lists.pack n (Tests.tensor (Corr.onMom (Corr.oneTest (z 0)))
          (flip n (euclideanTest (Fin.tail z)))) := by
      apply SchwartzMap.ext
      intro p
      rfl
    rw [← hf,successive_apply,← relative_apply]
    exact germ_eq ht.lowered (causal_closed _) (Wightman.System.factor_germ hz)
  rw [fac x hx,fac y hy,he]
  exact h.leading (flip n (euclideanTest (Fin.tail y)))
    (Corr.onMom (Corr.oneTest (x 0))) (Corr.onMom (Corr.oneTest (y 0)))
    ((Wightman.System.initial_value (hx 0)).trans
    (Wightman.System.initial_value (hy 0)).symm)

theorem ShiftInvariant.anchor (h : ShiftInvariant T) (ht : TailSupport T)
    {x : Points n} (hx : x ∈ chamber n) :
    euclidean T x = QFT.value (relative T) (gaps unitTime x) := by
  have ha := (gaps_positive (a := unitTime) zero_lt_one).mpr (jump_ordered hx)
  cases n with
  | zero => exact congrArg (QFT.value (relative T)) (Subsingleton.elim _ _)
  | succ n =>
    apply h.first ht hx ha
    funext j
    exact (jump_succ x j).trans (gaps_succ _ _ _).symm

end JointVacuum

end TensorWightman.QFT
