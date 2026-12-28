module

public import TensorWightman.RayEstimates

@[expose] public section

/-!
# Existence of a tempered limit on a single ray

The boundary value is constructed as a continuous functional.
No limiting distribution is among the hypotheses.
-/

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Real

namespace TensorWightman.QFT

namespace Schwartz

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A pointwise limit of tempered distributions along a nontrivial
countably generated filter is tempered. -/
theorem weak_functional {I : Type} {L : Filter I} [L.NeBot] [L.IsCountablyGenerated]
    (A : I → S P →L[ℂ] ℂ) {w : S P → ℂ}
    (hw : ∀ f, Tendsto (fun i => A i f) L (𝓝 (w f))) :
    ∃ T : S P →L[ℂ] ℂ, ∀ f, T f = w f := by
  have he : Tendsto (fun i f => A i f) L (𝓝 w) := tendsto_pi_nhds.mpr hw
  let D : S P →ₗ[ℂ] ℂ := linearMapOfTendsto w (fun i => (A i).toLinearMap) he
  obtain ⟨u,hu⟩ := exists_seq_tendsto L
  have hb (f : S P) : BoundedAt (A ∘ u) f := by
    obtain ⟨C,hC⟩ := ((hw f).comp hu).norm.bddAbove_range
    exact ⟨C,fun i => hC (mem_range_self i)⟩
  obtain ⟨p,hp,h⟩ := test_bound _ hb
  refine ⟨⟨D,?_⟩,fun _ => rfl⟩
  apply continuous_of_continuousAt_zero D
  rw [ContinuousAt,map_zero,tendsto_zero_iff_norm_tendsto_zero]
  have h0 : Tendsto p (𝓝 0) (𝓝 0) := by simpa using! hp.tendsto 0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
    (fun _ => norm_nonneg _) fun f =>
      le_of_tendsto ((hw f).comp hu).norm (Eventually.of_forall (h f))

end Schwartz

namespace Forward
open Profile Tube JointVacuum
open Scalar.TimeFirst (transport Test)

variable {n : ℕ} {J : Set (Fin n)} {I : Type} {A : I → Functional n}
    {G : I → ComplexPoints n → ℂ} {y : RealPoints n}

/-- Unlike the compact-test trace used for uniqueness, this trace
asserts a limit on every joint Schwartz test. -/
def FullTrace (G : ComplexPoints n → ℂ) (y : RealPoints n) (T : Functional n) : Prop :=
  ∀ f : Test n, Tendsto (evaluate G y f) (𝓝[>] 0) (𝓝 (T (transport n f)))

theorem FullTrace.unique {g : ComplexPoints n → ℂ} {S T : Functional n}
    (h : FullTrace g y S) (k : FullTrace g y T) : S = T := by
  apply ContinuousLinearMap.ext
  intro F
  obtain ⟨f,rfl⟩ := (transport n).surjective F
  exact tendsto_nhds_unique (h f) (k f)

theorem RayBound.tempered (h : RayBound G y) (ha : ∀ i, Regular J (G i))
    (hy : y ∈ Directions J) (i : I) : ∃! T, FullTrace (G i) y T := by
  classical
  choose w hw using h.limits ha hy i
  have hd (s : ℝ) (hs : 0 < s) := (ha i).density (directions_smul hy hs)
  let B (s : ℝ) : Test n →L[ℂ] ℂ := if hs : 0 < s then (hd s hs).choose else 0
  have hb (f : Test n) : Tendsto (fun s => B s f) (𝓝[>] 0) (𝓝 (w f)) := by
    apply (hw f).congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : 0 < s := hs
    rw [show B s = (hd s hs').choose by simp [B,hs']]
    exact ((hd s hs').choose_spec f).symm
  obtain ⟨U,hU⟩ := Schwartz.weak_functional B hb
  let T := U.comp (transport n).symm.toContinuousLinearMap
  have ht : FullTrace (G i) y T := by
    intro f
    change Tendsto _ _ (𝓝 (U ((transport n).symm (transport n f))))
    rw [(transport n).symm_apply_apply,hU]
    exact hw f
  exact ⟨T,ht,fun _ k => k.unique ht⟩

theorem RayBound.uniform_error (h : RayBound G y) (ha : ∀ i, Regular J (G i))
    (hy : y ∈ Directions J) (hw : ∀ i, FullTrace (G i) y (A i)) (f : Test n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i t, 0 < t → t ≤ 1 →
      ‖evaluate (G i) y f t - A i (transport n f)‖ ≤ C * t :=
  h.error ha hy f fun i => hw i f

end Forward
end TensorWightman.QFT
