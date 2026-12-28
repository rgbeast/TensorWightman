module

public import TensorWightman.CountableReduction

@[expose] public section

/-!
# One increasing sequence of finite rational trials

Given countably many tests, each stage needs only finitely many Gaussian
rational numbers. The error in each test and the slack in each radius
tend to zero. No compatibility between stages is assumed.
-/

noncomputable section
open Function Filter Set Topology
open scoped Real Classical

namespace TensorWightman.QFT.Constraints
open Reconstruction (rationalComplex complex_sequence)
open ComponentData.FiniteTests (tolerance tolerance_zero tolerance_positive)

variable {X : Type} {P : Set (Clause X)} {B : X → ℝ} {a : X → ℂ}

def RationalTrial (B : X → ℝ) {P : Set (Clause X)} (s : Finset P) (k : ℕ) : Prop :=
  ∃ q : ↥(unknowns s) → ℚ × ℚ,
    (∀ x, ‖rationalComplex (q x)‖ < B x.val + tolerance k) ∧
    ∀ c ∈ s, c.val.error (fill _ (rationalComplex ∘ q)) < tolerance k

theorem Models.rational (h : Models a P) (hb : ∀ x, ‖a x‖ ≤ B x) (s : Finset P) (k : ℕ) :
    RationalTrial B s k := by
  choose q hq using fun x => complex_sequence (a x)
  let u : ℕ → X → ℂ := fun j x => rationalComplex (q x j)
  have ht : Tendsto u atTop (𝓝 a) := tendsto_pi_nhds.mpr hq
  have he : ∀ᶠ j in atTop, ∀ c ∈ s, c.val.error (u j) < tolerance k :=
    (eventually_all_finset s).mpr fun c _ =>
      ((c.val.continuous.tendsto _).comp ht).eventually
        (gt_mem_nhds ((h _ c.property).trans_lt (tolerance_positive k)))
  have hv : ∀ᶠ j in atTop, ∀ x ∈ unknowns s, ‖u j x‖ < B x + tolerance k :=
    (eventually_all_finset _).mpr fun x _ =>
      (hq x).norm.eventually (gt_mem_nhds ((hb x).trans_lt
        (lt_add_of_pos_right _ (tolerance_positive k))))
  obtain ⟨j,hj,hv⟩ := (he.and hv).exists
  refine ⟨fun x => q x.val j,fun x => hv x.val x.property,fun c hc => ?_⟩
  refine lt_of_eq_of_lt (c.val.congr ?_) (hj c hc)
  intro x hx
  have hm : x ∈ unknowns s := Finset.mem_biUnion.mpr ⟨c,hc,hx⟩
  simp only [fill,dite_eq_left hm,comp_apply,u]

theorem exhaustion (hp : P.Countable) :
    ∃ s : ℕ → Finset P, Monotone s ∧ Tendsto s atTop atTop := by
  let := hp.to_subtype
  obtain ⟨u,hu⟩ := exists_injective_nat P
  let h (k : ℕ) := (finite_Iic k).preimage (hu.injOn (s := u ⁻¹' Iic k))
  let s := fun k => (h k).toFinset
  have he (p : P) (k) : p ∈ s k ↔ u p ≤ k := (h k).mem_toFinset
  have hm : Monotone s := fun k m hkm p hp => (he p m).mpr (((he p k).mp hp).trans hkm)
  exact ⟨s,hm,tendsto_atTop_finset_of_monotone hm (fun p => ⟨u p,(he p _).mpr le_rfl⟩)⟩

theorem rational_iff (hb : ∀ x, 0 ≤ B x) {s : ℕ → Finset P} (hs : Tendsto s atTop atTop) :
    (∀ k, RationalTrial B (s k) k) ↔ Feasible B P := by
  constructor
  · intro h
    choose q hq using h
    let v := fun k => fill _ (rationalComplex ∘ q k)
    have hv (x : X) (k : ℕ) : ‖v k x‖ ≤ B x + tolerance k := by
      simp only [v,fill]
      split_ifs with hm
      · exact ((hq k).1 ⟨x,hm⟩).le
      rw [norm_zero]
      exact add_nonneg (hb x) (tolerance_positive k).le
    obtain ⟨u,hu⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
    have hm (x : X) (k : ℕ) : ‖v k x‖ ≤ B x + 1 := by
      refine (hv x k).trans (add_le_add_right ?_ _)
      rw [tolerance,div_le_iff₀ (by positivity),one_mul]
      exact le_add_of_nonneg_left (Nat.cast_nonneg _)
    choose a ha using fun x => JointVacuum.ultralimit_scalar u (fun k => v k x) (hm x)
    have ht : Tendsto v u (𝓝 a) := tendsto_pi_nhds.mpr ha
    have hz := tolerance_zero.mono_left hu
    have he : Models a P := by
      intro c hc
      apply le_of_tendsto_of_tendsto ((c.continuous.tendsto _).comp ht) hz
      let p : P := ⟨c,hc⟩
      filter_upwards [(hs.eventually (eventually_ge_atTop {p})).filter_mono hu] with k hk
      exact ((hq k).2 p (hk (Finset.mem_singleton_self _))).le
    apply he.feasible
    intro x
    have hl := hz.const_add (B x)
    rw [add_zero] at hl
    exact le_of_tendsto_of_tendsto (ha x).norm hl (Eventually.of_forall (hv x))
  intro h
  obtain ⟨a,ha,h⟩ := h.realize hb
  exact fun k => h.rational ha _ k

end TensorWightman.QFT.Constraints
