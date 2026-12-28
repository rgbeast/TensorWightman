module

public import TensorWightman.UniformSchwartz

@[expose] public section

/-!
# Weak limits with moving Schwartz tests

For arbitrary filters the boundedness assumption concerns the whole
family. For a weakly convergent sequence it follows from convergence.
The parameter of the tests may vary independently of the index.
-/

noncomputable section
open Function Filter Set Topology
open scoped Real

namespace TensorWightman.QFT.Schwartz

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {I : Type} {L : Filter I} {T : I → S P →L[ℂ] ℂ} {D : S P →L[ℂ] ℂ}

theorem moving (hb : ∀ f, BoundedAt T f)
    (hw : ∀ f, Tendsto (fun i => T i f) L (𝓝 (D f)))
    {X : Type*} {M : Filter X} {u : X → I} (hu : Tendsto u M L)
    {v : X → S P} {f : S P} (hv : Tendsto v M (𝓝 f)) :
    Tendsto (fun x => T (u x) (v x)) M (𝓝 (D f)) := by
  obtain ⟨p,hp,h⟩ := test_bound T hb
  have hz : Tendsto (fun x => p (v x - f)) M (𝓝 0) := by
    simpa using! (hp.tendsto (f - f)).comp (hv.sub (tendsto_const_nhds (x := f)))
  have hd : Tendsto (fun x => T (u x) (v x - f)) M (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <|
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz
        (fun _ => norm_nonneg _) (fun x => h _ _)
  simpa [Function.comp_def] using! hd.add ((hw f).comp hu)

/-- Weak convergence is locally uniform on every continuous family of tests. -/
theorem uniform_tests (hb : ∀ f, BoundedAt T f)
    (hw : ∀ f, Tendsto (fun i => T i f) L (𝓝 (D f)))
    {X : Type*} [TopologicalSpace X] {s : Set X} {v : X → S P} (hv : ContinuousOn v s) :
    TendstoLocallyUniformlyOn (fun i x => T i (v x)) (fun x => D (v x)) L s := by
  rw [tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro x hx
  have ht : Tendsto (fun p : I × X => v p.2) (L ×ˢ 𝓝[s] x) (𝓝 (v x)) :=
    (hv x hx).tendsto.comp tendsto_snd
  exact (((D.continuous.tendsto _).comp ht).prodMk_nhds
    (moving hb hw tendsto_fst ht)).mono_right (nhds_le_uniformity _)

theorem moving_sequence {A : ℕ → S P →L[ℂ] ℂ}
    (hw : ∀ f, Tendsto (fun i => A i f) atTop (𝓝 (D f)))
    {v : ℕ → S P} {f : S P} (hv : Tendsto v atTop (𝓝 f)) :
    Tendsto (fun i => A i (v i)) atTop (𝓝 (D f)) := by
  apply moving _ hw tendsto_id hv
  intro g
  obtain ⟨C,hC⟩ := (hw g).norm.bddAbove_range
  exact ⟨C,fun i => hC (mem_range_self i)⟩

end TensorWightman.QFT.Schwartz
