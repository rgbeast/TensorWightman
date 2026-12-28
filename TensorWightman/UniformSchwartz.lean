module

public import TensorWightman.WeakLimit

@[expose] public section

/-!
# Bounded families of tempered distributions

A pointwise bounded family of distributions defines a single
continuous linear map into bounded functions with the supremum norm.
The Baire argument uses the Schwartz topology of the test space.
-/

noncomputable section
open Function Filter Set Topology
open scoped Real BoundedContinuousFunction

namespace TensorWightman.QFT.Schwartz

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

abbrev Sequences := ℕ →ᵇ ℂ

def BoundedAt {I : Type} (T : I → S P →L[ℂ] ℂ) (f : S P) :=
  ∃ C : ℝ, ∀ i, ‖T i f‖ ≤ C

theorem collect_family {I : Type} [TopologicalSpace I] [DiscreteTopology I] [Nonempty I]
    (T : I → S P →L[ℂ] ℂ) (h : ∀ f, BoundedAt T f) :
    ∃ A : S P →L[ℂ] (I →ᵇ ℂ), ∀ f i, A f i = T i f := by
  let A : S P →ₗ[ℂ] (I →ᵇ ℂ) := {
    toFun := fun f => BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
      (fun i => T i f) (h f).choose (h f).choose_spec
    map_add' := by
      intro f g
      apply BoundedContinuousFunction.ext
      exact fun i => map_add (T i) f g
    map_smul' := by
      intro c f
      apply BoundedContinuousFunction.ext
      exact fun i => _root_.map_smul (T i) c f }
  refine ⟨⟨A,?_⟩,fun _ _ => rfl⟩
  let : BaireSpace (S P) := baire
  let U (n : ℕ) := {f : S P | ∀ i, ‖T i f‖ ≤ n}
  have hc (n : ℕ) : IsClosed (U n) := by
    simp only [U,ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (T i).continuous.norm continuous_const
  have hu : ⋃ n, U n = univ := by
    apply eq_univ_of_forall
    intro f
    obtain ⟨C,hC⟩ := h f
    obtain ⟨n,hn⟩ := exists_nat_gt C
    exact mem_iUnion.mpr ⟨n,fun i => (hC i).trans hn.le⟩
  obtain ⟨n,f,hf⟩ := nonempty_interior_of_iUnion_of_closed hc hu
  have bound {g} (hg : g ∈ U n) : ‖A g‖ ≤ n :=
    BoundedContinuousFunction.norm_le_of_nonempty.mpr hg
  have hb : ∀ᶠ g in 𝓝 (0 : S P), ‖A g‖ ≤ 2*n := by
    have ht : Tendsto (fun g : S P => g + f) (𝓝 0) (𝓝 f) := by
      simpa using! (tendsto_id (x := (𝓝 (0 : S P)))).add (tendsto_const_nhds (x := f))
    filter_upwards [ht.eventually (mem_interior_iff_mem_nhds.mp hf)] with g hg
    rw [show A g = A (g + f) - A f by rw [map_add,add_sub_cancel_right],two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (bound hg) (bound (interior_subset hf)))
  apply continuous_of_continuousAt_zero A
  rw [ContinuousAt,map_zero,Metric.tendsto_nhds]
  intro ε he
  let c := (2*n + 1 : ℝ)/ε
  have hc' : 0 < c := by dsimp only [c]; positivity
  have ht : Tendsto (fun g : S P => (c : ℂ) • g) (𝓝 0) (𝓝 0) := by
    simpa using! ((continuous_const (y := (c:ℂ))).smul
      (continuous_id (X := S P))).tendsto 0
  filter_upwards [ht.eventually hb] with g hg
  rw [dist_zero_right]
  rw [_root_.map_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg hc'.le] at hg
  apply lt_of_mul_lt_mul_left _ hc'.le
  rw [show c * ε = 2 * n + 1 from div_mul_cancel₀ _ he.ne']
  linarith

theorem collect (T : ℕ → S P →L[ℂ] ℂ) (h : ∀ f, BoundedAt T f) :
    ∃ A : S P →L[ℂ] Sequences, ∀ f i, A f i = T i f :=
  collect_family T h

theorem test_bound {I : Type} (T : I → S P →L[ℂ] ℂ) (h : ∀ f, BoundedAt T f) :
    ∃ p : Seminorm ℂ (S P), Continuous p ∧ ∀ f i, ‖T i f‖ ≤ p f := by
  rcases isEmpty_or_nonempty I with hi|hi
  · exact ⟨0,continuous_const,fun _ i => isEmptyElim i⟩
  let : TopologicalSpace I := ⊥
  let : DiscreteTopology I := ⟨rfl⟩
  obtain ⟨A,hA⟩ := collect_family T h
  refine ⟨(normSeminorm ℂ (I →ᵇ ℂ)).comp A.toLinearMap,A.continuous.norm,fun f i => ?_⟩
  rw [← hA]
  exact (A f).norm_coe_le_norm i

end TensorWightman.QFT.Schwartz
