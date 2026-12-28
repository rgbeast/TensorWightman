module

public import TensorWightman.ForwardKernel
public import TensorWightman.UniformSchwartz

@[expose] public section

/-!
# Uniform polynomial control on a full forward tube

The exponent and coefficient are independent of the height, the real
configuration and the choice of a positive lower bound on the light
cone margins. For a pointwise bounded family they can be chosen
simultaneously. Compact-height control with the same exponent follows.
-/

noncomputable section
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.Forward
open Profile Tube JointVacuum
open Schwartz (BoundedAt)

variable {n : ℕ} {J : Set (Fin n)} {T : Functional n}
    {C : ℝ} {N : ℕ} {K : Set (RealPoints n)}

def Estimate (J : Set (Fin n)) (T : Functional n) (C : ℝ) (N : ℕ) : Prop :=
  ∀ c : ℝ, 0 < c → c ≤ 1 → ∀ z : ComplexPoints n, Margin J c (imagPart z) →
    ‖kernel J T z‖ ≤ C * (1 + ‖z‖ + c⁻¹)^N

lemma growth_of_seminorm (J : Set (Fin n)) (p : Seminorm ℂ (RawTest n)) (hp : Continuous p) :
    ∃ C : ℝ, ∃ N : ℕ, 0 < C ∧ ∀ T : Functional n,
      Supported J T → (∀ f, ‖relative T f‖ ≤ p f) → Estimate J T C N := by
  obtain ⟨B,N,hB,h⟩ := Residual.packet_growth_of_bound (carrier_closed J) p hp
  refine ⟨B * (1 + ‖complexPhase n‖)^N,N,by positivity,fun T hs hb c hc hc' z hm => ?_⟩
  have hd := damped_phase (hm.damped hc)
  apply (h _ hs hb c hc hc' _ hd).trans
  rw [mul_assoc,← mul_pow]
  apply mul_le_mul_of_nonneg_left _ hB.le
  apply pow_le_pow_left₀ (by positivity)
  nlinarith [norm_nonneg z,norm_nonneg (complexPhase n),(complexPhase n).le_opNorm z,
    mul_nonneg (norm_nonneg (complexPhase n)) (inv_nonneg.mpr hc.le)]

theorem Supported.growth (h : Supported J T) : ∃ C : ℝ, ∃ N : ℕ, 0 < C ∧ Estimate J T C N := by
  let p := (normSeminorm ℂ ℂ).comp (relative T).toLinearMap
  obtain ⟨C,N,hC,hb⟩ := growth_of_seminorm J p (relative T).continuous.norm
  exact ⟨C,N,hC,hb T h fun _ => le_rfl⟩

theorem family_growth {I : Type} {A : I → Functional n}
    (hs : ∀ i, Supported J (A i)) (hb : ∀ f, BoundedAt A f) :
    ∃ C : ℝ, ∃ N : ℕ, 0 < C ∧ ∀ i, Estimate J (A i) C N := by
  have he (f : RawTest n) : BoundedAt (fun i => relative (A i)) f :=
    hb (toPosition _ (Lists.pull _ (Wightman.System.flip _ f)))
  obtain ⟨p,hp,h⟩ := Schwartz.test_bound _ he
  obtain ⟨C,N,hC,he⟩ := growth_of_seminorm J p hp
  exact ⟨C,N,hC,fun i => he (A i) (hs i) fun f => h f i⟩

theorem compact_margin (hk : IsCompact K) (he : K ⊆ Directions J) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ y ∈ K, Margin J c y := by
  have hu : ∀ᶠ c : ℝ in 𝓝 0, ∀ y ∈ K, Margin J c y := by
    apply hk.eventually_forall_of_forall_eventually
    intro y hy
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro hi
    have h : (0,y) ∈ {p : ℝ × RealPoints n | p.1 < margin p.2 i} := he hy i hi
    filter_upwards [(isOpen_lt continuous_fst ((margin_continuous i).comp continuous_snd)).mem_nhds h]
      with q hq
    exact (show q.1 < margin q.2 i from hq).le
  have hp : ∀ᶠ c : ℝ in 𝓝[>] 0, 0 < c := self_mem_nhdsWithin
  have ht : ∀ᶠ c : ℝ in 𝓝 0, c ≤ 1 := ge_mem_nhds zero_lt_one
  exact (hp.and (eventually_nhdsWithin_of_eventually_nhds (ht.and hu))).exists

theorem compact_growth_of_estimate (hC : 0 < C) (N : ℕ)
    (hk : IsCompact K) (he : K ⊆ Directions J) :
    ∃ D : ℝ, 0 < D ∧ ∀ T : Functional n, Estimate J T C N →
      ∀ x y : RealPoints n, y ∈ K → ‖kernel J T (point x y)‖ ≤ D * (1 + ‖x‖)^N := by
  obtain ⟨c,hc,hc',hm⟩ := compact_margin hk he
  obtain ⟨R,hR⟩ := hk.exists_bound_of_continuousOn continuous_id.continuousOn
  let M := max R 0
  have hM : 0 ≤ M := le_max_right _ _
  refine ⟨C * (1 + M + c⁻¹)^N,by positivity,fun T h x y hy => ?_⟩
  have hd : ‖y‖ ≤ M := (hR y hy).trans (le_max_left _ _)
  apply (h c hc hc' (point x y) (by rw [imag_point]; exact hm y hy)).trans
  rw [mul_assoc,← mul_pow]
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply pow_le_pow_left₀ (by positivity)
  nlinarith [point_norm x y,mul_nonneg hM (norm_nonneg x),
    mul_nonneg (inv_nonneg.mpr hc.le) (norm_nonneg x)]

theorem Estimate.compact (h : Estimate J T C N) (hC : 0 < C)
    (hk : IsCompact K) (he : K ⊆ Directions J) :
    ∃ D : ℝ, 0 < D ∧ ∀ x y : RealPoints n, y ∈ K →
      ‖kernel J T (point x y)‖ ≤ D * (1 + ‖x‖)^N := by
  obtain ⟨D,hD,hd⟩ := compact_growth_of_estimate hC N hk he
  exact ⟨D,hD,hd T h⟩

theorem Supported.compact_growth (h : Supported J T) :
    ∃ N : ℕ, ∀ K : Set (RealPoints n), IsCompact K → K ⊆ Directions J →
      ∃ D : ℝ, 0 < D ∧ ∀ x y : RealPoints n, y ∈ K →
        ‖kernel J T (point x y)‖ ≤ D * (1 + ‖x‖)^N := by
  obtain ⟨_,N,hC,he⟩ := h.growth
  exact ⟨N,fun _ hk hs => he.compact hC hk hs⟩

end TensorWightman.QFT.Forward
