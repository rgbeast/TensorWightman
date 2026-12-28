module

public import TensorWightman.FullBoundary
public import TensorWightman.MovingTests

@[expose] public section

/-!
# Uniform estimates at the distributional boundary

The same continuous seminorm controls the error for all tests, all
directions, and every member of the family. The index, height and test
may approach their limits simultaneously along any filter.
-/

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Real

namespace TensorWightman.QFT.Forward
open Profile Tube JointVacuum
open Scalar.TimeFirst (transport Test)

variable {n : ℕ} {J : Set (Fin n)} {I : Type} {F : I → ComplexPoints n → ℂ}
    {A : I → Functional n} {D : Functional n} {L : Filter I}

theorem HeightBounds.seminorm (h : HeightBounds J F) (ha : ∀ i, Regular J (F i))
    (hw : ∀ i, BoundaryValue J (F i) (A i)) :
    ∃ p : Seminorm ℂ (Test n), Continuous p ∧ ∀ i, ∀ y ∈ Directions J, ‖y‖ ≤ 1 →
      ∀ f, dist (pairing (F i) f y) (A i (transport n f)) ≤ ‖y‖ * p f := by
  obtain ⟨v,hv⟩ := directions_nonempty J
  have he := h.error ha hv (fun i => (hw i).ray hv)
  choose T hT using fun q : I × Heights J 1 => (ha q.1).density q.2.property.1
  let B (q : I × Heights J 1) :=
    ((‖q.2.val‖ : ℂ)⁻¹) • (T q - (A q.1).comp (transport n).toContinuousLinearMap)
  have hB (q : I × Heights J 1) (f : Test n) :
      ‖B q f‖ = ‖q.2.val‖⁻¹ * dist (pairing (F q.1) f q.2.val) (A q.1 (transport n f)) := by
    rw [dist_eq_norm]
    simp only [B,smul_apply,sub_apply,
      ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,hT,pairing,
      norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
  have hb (f : Test n) : Schwartz.BoundedAt B f := by
    obtain ⟨C,hC,hc⟩ := he f
    refine ⟨C,fun q => ?_⟩
    rw [hB]
    have hq := hc q.1 _ q.2.property.1 q.2.property.2
    apply (mul_le_mul_of_nonneg_left hq (inv_nonneg.mpr (norm_nonneg _))).trans
    rcases (norm_nonneg q.2.val).eq_or_lt with hz|hz
    · simpa [← hz]
    rw [mul_comm C,inv_mul_cancel_left₀ hz.ne']
  obtain ⟨p,hp,k⟩ := Schwartz.test_bound B hb
  refine ⟨p,hp,fun i y hy hny f => ?_⟩
  rcases (norm_nonneg y).eq_or_lt with hz|hz
  · obtain ⟨C,_,hc⟩ := he f
    simpa [← hz] using! hc i y hy hny
  have hq := k f (i,⟨y,hy,hny⟩)
  rw [hB] at hq
  exact (inv_mul_le_iff₀ hz).mp hq

theorem HeightBounds.control (h : HeightBounds J F) (ha : ∀ i, Regular J (F i))
    (hw : ∀ i, BoundaryValue J (F i) (A i)) : ∀ f, Schwartz.BoundedAt A f := by
  obtain ⟨v,hv⟩ := directions_nonempty J
  intro g
  obtain ⟨f,rfl⟩ := (transport n).surjective g
  obtain ⟨B,_,hb⟩ := (h.ray hv).bounded ha hv f
  exact ⟨B,fun i => le_of_tendsto ((hw i).ray hv f).norm
    (BoundaryPowers.small_heights.mono fun s hs => hb i s hs.1 hs.2)⟩

theorem HeightBounds.simultaneous (h : HeightBounds J F) (ha : ∀ i, Regular J (F i))
    (hw : ∀ i, BoundaryValue J (F i) (A i))
    (hd : ∀ f, Tendsto (fun i => A i f) L (𝓝 (D f)))
    {X : Type*} {M : Filter X} {u : X → I} (hu : Tendsto u M L)
    {y : X → RealPoints n} (hy : Tendsto y M (𝓝[Directions J] 0))
    {g : X → Test n} {f : Test n} (hf : Tendsto g M (𝓝 f)) :
    Tendsto (fun x => pairing (F (u x)) (g x) (y x)) M (𝓝 (D (transport n f))) := by
  obtain ⟨p,hp,hb⟩ := h.seminorm ha hw
  have ht := Schwartz.moving (h.control ha hw) hd hu
    (((transport n).continuous.tendsto _).comp hf)
  have hz : Tendsto (fun x => ‖y x‖ * p (g x)) M (𝓝 0) := by
    simpa using! (hy.mono_right nhdsWithin_le_nhds).norm.mul ((hp.tendsto _).comp hf)
  apply ht.congr_dist
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
    (Eventually.of_forall fun _ => dist_nonneg)
  filter_upwards [hy.eventually self_mem_nhdsWithin,
    (hy.mono_right nhdsWithin_le_nhds).norm.eventually
      (ge_mem_nhds (by simp : ‖(0:RealPoints n)‖ < 1))] with x he hk
  rw [dist_comm]
  exact hb (u x) (y x) he hk (g x)

theorem uniform_error {A : I → Functional n} (ha : ∀ i, Supported J (A i))
    (hb : ∀ f, Schwartz.BoundedAt A f) :
    ∃ p : Seminorm ℂ (Test n), Continuous p ∧ ∀ i, ∀ y ∈ Directions J, ‖y‖ ≤ 1 →
      ∀ f, dist (pairing (kernel J (A i)) f y) (A i (transport n f)) ≤ ‖y‖ * p f := by
  obtain ⟨_,_,hC,he⟩ := family_growth ha hb
  exact (family_height he hC).seminorm (fun i => (ha i).extension.regular)
    (fun i => (ha i).full_boundary)

end TensorWightman.QFT.Forward
