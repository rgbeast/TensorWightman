module

public import TensorWightman.Slots

@[expose] public section

/-!
# The spectrum condition under a linear momentum map

For a distribution supported on a closed set, a linear map taking
that set into the forward cone gives a positive-energy translation
coefficient. The argument integrates in Schwartz space, so no measure
or pointwise interpretation of the distribution is required.
-/

noncomputable section
open MeasureTheory Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.JointVacuum
open Profile Tube Wightman Reconstruction
open Corr (SpaceTest)
open Last (wave mom pos futureSet)
open Last.Bochner (SpectralZero scale)
open Lists (Cut)

variable {n m d : ℕ}

/-- Signed, time-last momentum paired with a spacetime translation. -/
def total (n : ℕ) : Points n →L[ℝ] H4 :=
  mom.symm.toContinuousLinearMap.comp (∑ i : Fin n, System.pick i)

lemma total_apply (p : Points n) : total n p = mom.symm (∑ i, p i) := by
  simp only [total,ContinuousLinearMap.comp_apply,sum_apply]
  rfl

lemma total_future {p : Points n} (hp : Lists.sums p ∈ causal n) :
    total n p ∈ futureSet := by
  rw [total_apply,← Last.mom_future,mom.apply_symm_apply]
  exact Cut.sum_causal hp

/-- The standard suffix support set in the individual momentum variables. -/
def forwardCone (n : ℕ) : Set (Points n) := {p | Lists.sums p ∈ causal n}

lemma forwardCone_closed (n : ℕ) : IsClosed (forwardCone n) :=
  (causal_closed n).preimage (Lists.gaps n).continuous

/-- The right block of any cut is a suffix, including the empty suffix. -/
lemma right_causal (D : Cut n m d) {p : Points d} (hp : p ∈ forwardCone d) :
    Lists.sums (D.pair p).2 ∈ causal m := by
  induction D with
  | start m => exact hp
  | step C ih => exact Cut.tail_causal (ih hp)

/-- Evaluate the momentum conjugate to translation of the right block. -/
def rightFrequency (D : Cut n m d) : Points d →L[ℝ] H4 :=
  (total m).comp ((ContinuousLinearMap.snd ℝ (Points n) (Points m)).comp D.pair.toContinuousLinearMap)

lemma rightFrequency_future (D : Cut n m d) : MapsTo (rightFrequency D) (forwardCone d) futureSet :=
  fun _ hp => total_future (right_causal D hp)

section Modulation
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  (u : P →L[ℝ] H4)

def phaseForm : H4 →L[ℝ] Residual.Form P :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => (Residual.waves (.refl ℝ H4) x).comp u
    map_add' := by intro x y; rw [map_add]; rfl
    map_smul' := by intro r x; rw [_root_.map_smul]; rfl }

lemma pure_phase : Modulation.Pure (phaseForm u) :=
  fun x p => Residual.waves_re (.refl ℝ H4) x (u p)

def oscillate (F : SchwartzMap P ℂ) (x : H4) :=
  Modulation.shift (K := phaseForm u) (pure_phase u) F ((2*Real.pi)⁻¹ • x)

lemma oscillate_scale (F : SchwartzMap P ℂ) (x : H4) :
    oscillate u F (scale x) = Modulation.shift (K := phaseForm u) (pure_phase u) F x := by
  rw [oscillate,scale,inv_smul_smul₀ (by positivity : (2*Real.pi : ℝ) ≠ 0)]

lemma oscillate_apply (F : SchwartzMap P ℂ) (x : H4) (p : P) :
    oscillate u F x p = wave x (u p) * F p := by
  obtain ⟨a,rfl⟩ : ∃ a, x = scale a :=
    ⟨(2*Real.pi)⁻¹ • x,(smul_inv_smul₀ (by positivity : (2*Real.pi : ℝ) ≠ 0) x).symm⟩
  rw [oscillate_scale,scale,Last.wave_mode]
  rfl

/-- A frequency cutoff acting on an arbitrary Schwartz test. -/
def filtered (F : SchwartzMap P ℂ) (f : Last.Bochner.Test) :=
  (Modulation.summable (K := phaseForm u) (pure_phase u)
    (Last.Bochner.transform f) F volume).test

lemma filtered_apply (F : SchwartzMap P ℂ) (f : Last.Bochner.Test) (p : P) :
    filtered u F f p = f (u p) * F p := by
  change (∫ x : H4, (Last.Bochner.transform f x •
    Modulation.shift (K := phaseForm u) (pure_phase u) F x) p) = _
  rw [Last.Bochner.inverse f (u p),← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with x
  rw [smul_apply,smul_eq_mul]
  change Last.Bochner.transform f x * (mode x (u p) * F p) = _
  ring

lemma filter_identity (T : SchwartzMap P ℂ →L[ℂ] ℂ) (F : SchwartzMap P ℂ)
    (f : Last.Bochner.Test) :
    T (filtered u F f) = ∫ x, Last.Bochner.transform f x * T (oscillate u F (scale x)) := by
  rw [filtered,SchwartzIntegral.interchange]
  apply integral_congr_ae
  filter_upwards with x
  rw [oscillate_scale,_root_.map_smul,smul_eq_mul]

variable [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]

theorem spectral_of_support {T : SchwartzMap P ℂ →L[ℂ] ℂ} {C : Set P}
    (hc : IsClosed C) (ht : Carriers.OnCompact C T)
    (hu : MapsTo u C futureSet) (F : SchwartzMap P ℂ) :
    SpectralZero (fun x => T (oscillate u F x)) futureSetᶜ := by
  intro f _ hf
  rw [← filter_identity]
  refine (germ_eq ht hc (g := 0) ?_).trans (map_zero _)
  intro p hp
  have h : u p ∉ tsupport f := fun h => hf h (hu hp)
  filter_upwards [(notMem_tsupport_iff_eventuallyEq.mp h).comp_tendsto
    (u.continuous.tendsto p)] with q hq
  change f (u q) = 0 at hq
  rw [filtered_apply,hq,zero_mul,zero_apply]

end Modulation

/-- A unit point mass with positive energy reads the original test at the
signed momentum, with neither a reflected momentum nor a volume factor. -/
lemma point_mass (p : Four) (f : Last.Bochner.Test) :
    (∫ x, Last.Bochner.transform f x * character (pos.symm (scale x)) p) =
      f (mom.symm p) := by
  rw [Last.Bochner.inverse f (mom.symm p)]
  apply integral_congr_ae
  filter_upwards with x
  rw [mul_comm,← Last.wave_mode]
  have he := Last.pairing (pos.symm (scale x)) (mom.symm p)
  rw [pos.apply_symm_apply,mom.apply_symm_apply] at he
  rw [wave,character,← he]
  rfl

end TensorWightman.QFT.JointVacuum
