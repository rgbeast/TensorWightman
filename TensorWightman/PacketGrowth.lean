module

public import TensorWightman.ScaledPacket
public import TensorWightman.Cyclic

@[expose] public section

/-!
# Polynomial growth up to the boundary of a damping domain

A single exponent works for all frequency forms, including unbounded
imaginary heights. It is controlled by the finite collection of
Schwartz seminorms bounding the functional. A continuous bounding
seminorm also gives the same estimate for an entire family.
-/

noncomputable section
open MeasureTheory Set Function Metric Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.Residual
open SchwartzIntegral

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {A : Set P} {K : Set (Form P)}

theorem compact_damping (hk : IsCompact K) (hs : K ⊆ interior A) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ L ∈ K, Damped A c L := by
  have he : ∀ᶠ c : ℝ in 𝓝 0, ∀ L ∈ K, Damped A c L := by
    apply hk.eventually_forall_of_forall_eventually
    intro L hL
    obtain ⟨d,hd,h⟩ := hs hL
    have ht : ∀ᶠ z : ℝ × Form P in 𝓝 (0,L), z.1 < d/2 :=
      (continuous_fst.tendsto _).eventually (gt_mem_nhds (half_pos hd))
    have hu : ∀ᶠ z : ℝ × Form P in 𝓝 (0,L), z.2 ∈ ball L (d/2) :=
      (continuous_snd.tendsto _).eventually (ball_mem_nhds L (half_pos hd))
    filter_upwards [ht,hu] with z hz hu'
    intro p hp
    exact (h.perturb hu' p hp).trans (neg_le_neg (mul_le_mul_of_nonneg_right hz.le (norm_nonneg p)))
  have hpos : ∀ᶠ c : ℝ in 𝓝[>] 0, 0 < c := self_mem_nhdsWithin
  have ht : ∀ᶠ c : ℝ in 𝓝 0, c ≤ 1 := ge_mem_nhds zero_lt_one
  exact (hpos.and (eventually_nhdsWithin_of_eventually_nhds (ht.and he))).exists

variable [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]

theorem seminorm_growth (A : Set P) (p : Seminorm ℂ (SchwartzMap P ℂ)) (hp : Continuous p) :
    ∃ C : ℝ, ∃ N : ℕ, 0 < C ∧ ∀ (c : ℝ) (hc : 0 < c) (hc' : c ≤ 1)
      (L : Form P) (hd : Damped A c L),
      p (scaledPacket hc hc' hd) ≤ C * (1 + ‖L‖ + c⁻¹)^N := by
  obtain ⟨s,D,_,hD⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ P ℂ) p hp
  choose B hB hb using scaled_bound A
  let M := ∑ i ∈ s, B i.1 i.2
  let N := s.sup (fun i => i.1 + i.2)
  have hm : 0 ≤ M := Finset.sum_nonneg fun i _ => hB _ _
  have hd : 0 ≤ (D:ℝ) := D.property
  refine ⟨1 + D * M,N,by positivity,fun c hc hc' L h => ?_⟩
  let r := 1 + ‖L‖ + c⁻¹
  have hr : 1 ≤ r := by dsimp only [r]; linarith [norm_nonneg L,inv_pos.mpr hc]
  have hr' : 0 ≤ r := zero_le_one.trans hr
  let F := scaledPacket hc hc' h
  have he : s.sup (fam (P := P)) F ≤ M * r^N := by
    apply Seminorm.finset_sup_apply_le (mul_nonneg hm (pow_nonneg hr' _))
    rintro ⟨k,j⟩ hi
    apply (hb k j c hc hc' L h).trans
    have hm' : B k j ≤ M := Finset.single_le_sum (f := fun i : ℕ × ℕ => B i.1 i.2)
      (fun _ _ => hB _ _) hi
    have hn : k+j ≤ N := Finset.le_sup (f := fun i : ℕ × ℕ => i.1+i.2) hi
    exact mul_le_mul hm' (pow_le_pow_right₀ hr hn) (by positivity) hm
  have ht : p F ≤ (D:ℝ) * s.sup (fam (P := P)) F := hD F
  apply (ht.trans (mul_le_mul_of_nonneg_left he hd)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (pow_nonneg hr' _)

theorem packet_growth_of_bound (ha : IsClosed A)
    (p : Seminorm ℂ (SchwartzMap P ℂ)) (hp : Continuous p) :
    ∃ C : ℝ, ∃ N : ℕ, 0 < C ∧ ∀ W : SchwartzMap P ℂ →L[ℂ] ℂ,
      Carriers.OnCompact A W → (∀ F, ‖W F‖ ≤ p F) →
      ∀ (c : ℝ), 0 < c → c ≤ 1 → ∀ L : Form P, Damped A c L →
        ‖W (packet A L)‖ ≤ C * (1 + ‖L‖ + c⁻¹)^N := by
  obtain ⟨C,N,hC,h⟩ := seminorm_growth A p hp
  refine ⟨C,N,hC,fun W hw hb c hc hc' L hd => ?_⟩
  have he : W (scaledPacket hc hc' hd) = W (packet A L) :=
    QFT.germ_eq hw ha fun _ hx => scaled_germ hc hc' hd hx
  rw [← he]
  exact (hb _).trans (h c hc hc' L hd)

theorem packet_growth {W : SchwartzMap P ℂ →L[ℂ] ℂ} (hw : Carriers.OnCompact A W)
    (ha : IsClosed A) :
    ∃ C : ℝ, ∃ N : ℕ, 0 < C ∧
      ∀ (c : ℝ), 0 < c → c ≤ 1 → ∀ L : Form P, Damped A c L →
        ‖W (packet A L)‖ ≤ C * (1 + ‖L‖ + c⁻¹)^N := by
  let p := (normSeminorm ℂ ℂ).comp W.toLinearMap
  obtain ⟨C,N,hC,h⟩ := packet_growth_of_bound ha p W.continuous.norm
  exact ⟨C,N,hC,h W hw fun _ => le_rfl⟩

end TensorWightman.Residual
