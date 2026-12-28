module

public import OSComparison
public import TensorWightman.ScalarUniqueness
public import TensorWightman.WickIdentity
public import TensorWightman.ForwardRates
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# An independent check on Wick pairing and boundary integrability

Work with the original external comparator in three spatial dimensions.
An arbitrary Wick mate is unique at each arity from an open patch of
separated Euclidean tests. No linearity, spectral hypothesis, or growth on
the competing families is required. For Wightman data all real slices of
any such kernel are also genuinely integrable against Schwartz tests.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Set Function Filter Topology MeasureTheory
open scoped Real ContDiff
open TensorWightman TensorWightman.QFT TensorWightman.QFT.Scalar.TimeFirst
open TensorWightman.QFT.Forward
open Profile Tube JointVacuum
namespace TensorWightman.OS.ScalarBridge

variable {n : ℕ} {W V : RawFamily} {G H : ComplexPoints n → ℂ}

def wickConfig (x : Events n) : ComplexPoints n :=
  fun k => OSReconstructionAudit.wickRotatePoint (x k)

theorem wick_chart (x : Events n) : wickConfig x = wick (asFour n x) := by
  funext i
  rw [wick_apply]
  funext μ
  fin_cases μ <;> rfl

theorem wickConfig_continuous : Continuous (@wickConfig n) := by
  rw [show (@wickConfig n) = wick ∘ asFour n from funext wick_chart]
  exact (wick_continuous _).comp (asFour n).continuous

/-- All times are strictly positive and increasing. -/
def patch (n : ℕ) : Set (Events n) := (asFour n) ⁻¹' chamber n

theorem patch_open (n : ℕ) : IsOpen (patch n) :=
  (chamber_open n).preimage (asFour n).continuous

theorem patch_nonempty (n : ℕ) : (patch n).Nonempty := by
  obtain ⟨x,hx⟩ := chamber_nonempty n
  exact ⟨(asFour n).symm x,by simpa [patch] using hx⟩

theorem patch_domain {x : Events n} (hx : x ∈ patch n) :
    wickConfig x ∈ ForwardTube n := by
  rw [wick_chart,forwardTube_eq]
  exact wick_domain hx _

theorem patch_clear {x : Events n} (hx : x ∈ patch n) :
    x ∉ OSReconstructionAudit.coincidenceLocus 3 n := by
  rintro ⟨i,j,hij,he⟩
  apply hij
  apply chamber_injective hx
  exact congrArg (fun p => Last.pos.symm (front.symm p)) he

theorem patch_wick {U : Set (Events n)} (hu : U ⊆ patch n)
    (hd : DifferentiableOn ℂ G (ForwardTube n)) : ContinuousOn (G ∘ wickConfig) U :=
  hd.continuousOn.comp wickConfig_continuous.continuousOn (fun _ hx => patch_domain (hu hx))

theorem patch_eq {U : Set (Events n)} (hu : U ⊆ patch n) (ho : IsOpen U) (hn : U.Nonempty)
    (hd : DifferentiableOn ℂ G (ForwardTube n)) (he : DifferentiableOn ℂ H (ForwardTube n))
    (heq : EqOn (G ∘ wickConfig) (H ∘ wickConfig) U) : EqOn G H (ForwardTube n) := by
  obtain ⟨x,hx⟩ := hn
  rw [forwardTube_eq] at hd he ⊢
  refine wick_unique hd he (wick_domain (x := asFour n x) (hu hx) univ) ?_
  have hl := (asFour n).symm.continuous.tendsto (asFour n x)
  rw [(asFour n).symm_apply_apply] at hl
  filter_upwards [hl.eventually (ho.eventually_mem hx)] with z hz
  simpa only [comp_apply,wick_chart,(asFour n).apply_symm_apply] using heq hz

/-- The integrals on the patch do not invoke the default value for
a non-integrable function, regardless of the values off the patch. -/
theorem patch_integrable {U : Set (Events n)} (hu : U ⊆ patch n) (ho : IsOpen U)
    (hd : DifferentiableOn ℂ G (ForwardTube n)) (f : Test n)
    (hf : HasCompactSupport ⇑f) (hs : tsupport ⇑f ⊆ U) :
    Integrable (fun x => G (wickConfig x) * f x) := by
  refine Continuous.integrable_of_hasCompactSupport ?_ hf.mul_left
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ U
  · exact ((patch_wick hu hd).continuousAt (ho.mem_nhds hx)).mul f.continuous.continuousAt
  · have hz := notMem_tsupport_iff_eventuallyEq.mp (mt (@hs x) hx)
    refine (show ContinuousAt (fun _ : Events n => (0 : ℂ)) x from continuousAt_const).congr_of_eventuallyEq ?_
    filter_upwards [hz] with t ht
    change f t = 0 at ht
    simp [ht]

/-- Only compact tests in an arbitrarily small ordered patch are used. -/
theorem separated_ext {U : Set (Events n)} (hu : U ⊆ patch n) (ho : IsOpen U) (hn : U.Nonempty)
    (hd : DifferentiableOn ℂ G (ForwardTube n)) (he : DifferentiableOn ℂ H (ForwardTube n))
    (h : ∀ f : OSReconstructionAudit.ZeroTest 3 n,
      HasCompactSupport ⇑f.1 → tsupport ⇑f.1 ⊆ U →
      ∫ x, G (wickConfig x) * f.1 x = ∫ x, H (wickConfig x) * f.1 x) :
    EqOn G H (ForwardTube n) := by
  have a := patch_wick hu hd
  have b := patch_wick hu he
  apply patch_eq hu ho hn hd he
  refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ ho a b
  have hz : ∀ᵐ x ∂volume, x ∈ U → (G ∘ wickConfig - H ∘ wickConfig) x = 0 := by
    refine ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((a.sub b).locallyIntegrableOn ho.measurableSet) ?_
    intro g hg hgc hgs
    have h₁ := hgc.comp_left (g := Complex.ofRealCLM) (map_zero _)
    let f : Test n := h₁.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg)
    have hc : HasCompactSupport ⇑f := h₁
    have hs : tsupport ⇑f ⊆ U :=
      (tsupport_comp_subset (g := Complex.ofRealCLM) (map_zero _) g).trans hgs
    have hf : OSReconstructionAudit.vanishesOnDiagonal f := by
      intro k x hx
      exact image_eq_zero_of_notMem_tsupport fun ht =>
        patch_clear (hu (hs (tsupport_iteratedFDeriv_subset k ht))) hx
    have eq := h ⟨f,hf⟩ hc hs
    have i := patch_integrable hu ho hd f hc hs
    have j := patch_integrable hu ho he f hc hs
    rw [← sub_eq_zero,← integral_sub i j] at eq
    convert eq using 1
    apply integral_congr_ae
    filter_upwards with x
    change g x • (G (wickConfig x) - H (wickConfig x)) =
      G (wickConfig x) * (g x : ℂ) - H (wickConfig x) * (g x : ℂ)
    simp only [Complex.real_smul,mul_sub]
    ring
  rw [EventuallyEq,ae_restrict_iff' ho.measurableSet]
  exact hz.mono fun x he hx => sub_eq_zero.mp (he hx)

/-- The two exact equations on a kernel in the comparator, with no extra growth. -/
def BoundaryOf (W : RawFamily) (n : ℕ) (G : ComplexPoints n → ℂ) : Prop :=
  DifferentiableOn ℂ G (ForwardTube n) ∧
    ∀ (f : Test n) (y : Events n), y ∈ ForwardDirections n →
      Tendsto (fun s : ℝ => ∫ x : Events n, G (point x (s • y)) * f x)
        (𝓝[>] 0) (𝓝 (W n f))

def Paired (S : OSReconstructionAudit.SchwingerFamily 3)
    (W : RawFamily) (n : ℕ) (G : ComplexPoints n → ℂ) : Prop :=
  BoundaryOf W n G ∧ ∀ f : OSReconstructionAudit.ZeroTest 3 n,
    S n f = ∫ x, G (wickConfig x) * f.1 x

variable {S R : OSReconstructionAudit.SchwingerFamily 3}

theorem pair_iff : OSReconstructionAudit.wickPair S W ↔ ∀ n, ∃ G, Paired S W n G := by
  unfold OSReconstructionAudit.wickPair Paired BoundaryOf
  simp only [literal,direction,ray_point,and_assoc]
  rfl

theorem BoundaryOf.same (h : BoundaryOf W n G) (k : BoundaryOf V n H)
    (heq : EqOn G H (ForwardTube n)) : W n = V n := by
  obtain ⟨y,hy⟩ := directions_nonempty (univ : Set (Fin n))
  have hdir : y ∈ ForwardDirections n := (forwardDirections_eq n).symm ▸ hy
  rw [forwardTube_eq] at heq
  funext f
  refine tendsto_nhds_unique ((h.2 f y hdir).congr' ?_) (k.2 f y hdir)
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact integral_congr_ae (ae_of_all _ fun x => congrArg (· * f x)
    (heq (point_mem x (directions_smul hy ht))))

/-- Even the Schwinger families need only agree at this arity on compact
zero-diagonal tests contained in the chosen open set. -/
theorem paired_patch_unique {U : Set (Events n)} (hu : U ⊆ patch n) (ho : IsOpen U)
    (hn : U.Nonempty) (h : Paired S W n G) (k : Paired R V n H)
    (heq : ∀ f : OSReconstructionAudit.ZeroTest 3 n,
      HasCompactSupport ⇑f.1 → tsupport ⇑f.1 ⊆ U → S n f = R n f) :
    EqOn G H (ForwardTube n) ∧ W n = V n := by
  have eh := separated_ext hu ho hn h.1.1 k.1.1 fun f hf hs =>
    (h.2 f).symm.trans ((heq f hf hs).trans (k.2 f))
  exact ⟨eh,h.1.same k.1 eh⟩

/-- The uniqueness part alone of the original-growth extension at d = 3.
This does not assume existence, growth, the OS axioms, or Wightman axioms. -/
theorem wick_unique_of_pair (h : OSReconstructionAudit.wickPair S W)
    (k : OSReconstructionAudit.wickPair S V) : W = V := by
  funext n
  obtain ⟨G,hG⟩ := pair_iff.mp h n
  obtain ⟨H,hH⟩ := pair_iff.mp k n
  exact (paired_patch_unique Subset.rfl (patch_open n) (patch_nonempty n) hG hH
    (fun _ _ _ => rfl)).2

/-- Any holomorphic kernel with the stated boundary of a Wightman family
coincides on its tube with the canonical difference kernel. -/
theorem BoundaryOf.recognized (Z : OSReconstructionAudit.Wightman 3)
    (h : BoundaryOf Z.W n G) :
    EqOn G (kernel (afterFirst n) (toLast (packed Z) n)) (ForwardTube n) ∧
      AnalyticWitness Z.W n G := by
  obtain ⟨y,hy⟩ := directions_nonempty (univ : Set (Fin n))
  rw [← forwardDirections_eq] at hy
  have s := (of_comparator Z).toAxioms.spectral_support
  have g : AnalyticWitness (raw (packed Z)) n G := by
    apply (s.ray_iff hy).mp
    refine ⟨h.1,fun f _ => ?_⟩
    simpa only [ray_point] using! h.2 f y hy
  exact ⟨s.witness_iff.mp g,g⟩

theorem regular_slices {J : Set (Fin n)} (h : Regular J G) (y : Events n)
    (hy : y ∈ Directions J) (f : Test n) :
    Integrable (fun x => G (point x y) * f x) := by
  obtain ⟨C,N,_,hb⟩ := h.growth {y} isCompact_singleton (singleton_subset_iff.mpr hy)
  exact Schwartz.polynomial_integrable volume (slice_continuous h.holomorphic.continuousOn hy)
    (fun x => hb x y (mem_singleton y)) f

theorem BoundaryOf.integrable (Z : OSReconstructionAudit.Wightman 3)
    (h : BoundaryOf Z.W n G) (y : Events n) (hy : y ∈ ForwardDirections n)
    (r : ℝ) (hr : 0 < r) (f : Test n) :
    Integrable (fun x => G (fun i μ => (x i μ : ℂ) + r * (y i μ : ℂ) * Complex.I) * f x) := by
  have e := (h.recognized Z).2
  rw [AnalyticWitness,forwardTube_eq,forwardDirections_eq] at e
  rw [forwardDirections_eq] at hy
  have reg : Regular univ G := ⟨e.1,e.2.1⟩
  simpa only [ray_point] using! regular_slices reg (r • y) (directions_smul hy hr) f

/-- In the unrestricted Euclidean integral, one nonzero value together
with linearity forces integrability for every zero-diagonal test. -/
theorem Paired.integrable_of_nonzero (h : Paired S W n G)
    (hl : IsLinearMap ℂ (S n)) (hn : ∃ f, S n f ≠ 0)
    (f : OSReconstructionAudit.ZeroTest 3 n) :
    Integrable (fun x => G (wickConfig x) * f.1 x) := by
  have hi (g : OSReconstructionAudit.ZeroTest 3 n) (hg : S n g ≠ 0) :
      Integrable (fun x => G (wickConfig x) * g.1 x) :=
    Classical.byContradiction fun hn => hg ((h.2 g).trans (integral_undef hn))
  by_cases hf : S n f ≠ 0
  · exact hi f hf
  obtain ⟨g,hg⟩ := hn
  have ht := (hi (f+g) (by rwa [hl.map_add,not_ne_iff.mp hf,zero_add])).sub (hi g hg)
  refine ht.congr (ae_of_all _ fun x => ?_)
  change G (wickConfig x) * (f.1 x + g.1 x) - G (wickConfig x) * g.1 x = _
  rw [mul_add,add_sub_cancel_right]

/-- When the Schwinger functional at this arity vanishes identically,
the kernel vanishes on the tube. No values are asserted outside the tube. -/
theorem Paired.zero (h : Paired S W n G) (hz : ∀ f, S n f = 0) :
    EqOn G 0 (ForwardTube n) ∧ W n = 0 := by
  have z : Paired S (fun _ _ => 0) n 0 := by
    refine ⟨⟨differentiableOn_const _,fun _ _ _ => ?_⟩,fun f => ?_⟩
    · simp
    · simp [hz f]
  exact paired_patch_unique Subset.rfl (patch_open n) (patch_nonempty n) h z (fun _ _ _ => rfl)

/-- An explicitly integrable formulation at every arity. Off the tube one is
free to choose a new zero kernel when the entire arity vanishes. -/
def IntegrablePair (S : OSReconstructionAudit.SchwingerFamily 3) (W : RawFamily) :=
  ∀ n, ∃ G, Paired S W n G ∧
    (∀ (y : Events n), y ∈ ForwardDirections n → ∀ (t : ℝ), 0 < t →
      ∀ f : Test n, Integrable (fun x => G (point x (t • y)) * f x)) ∧
    ∀ f : OSReconstructionAudit.ZeroTest 3 n,
      Integrable (fun x => G (wickConfig x) * f.1 x)

/-- Equivalent existence, without asserting integrability outside the tube
for *every choice* of a witness to an identically zero arity. -/
theorem integrable_pair_iff (Z : OSReconstructionAudit.Wightman 3)
    (hl : ∀ n, IsLinearMap ℂ (S n)) :
    OSReconstructionAudit.wickPair S Z.W ↔ IntegrablePair S Z.W := by
  rw [pair_iff]
  refine ⟨fun h n => ?_,fun h n => (h n).imp fun _ v => v.1⟩
  obtain ⟨G,hG⟩ := h n
  by_cases hs : ∃ f, S n f ≠ 0
  · refine ⟨G,hG,fun y hy t ht f => ?_,hG.integrable_of_nonzero (hl n) hs⟩
    simpa only [ray_point] using! hG.1.integrable Z y hy t ht f
  push Not at hs
  have h0 := (hG.zero hs).2
  refine ⟨0,⟨⟨differentiableOn_const _,fun f y _ => ?_⟩,fun f => ?_⟩,
    fun y _ t _ f => ?_,fun f => ?_⟩
  · simp [h0]
  · simp [hs f]
  · simp
  · simp

/-- Isolate precisely what remains of the OS-II forward statement. -/
theorem osii_reduction : OSReconstructionAudit.EToROSII 3 ↔
    ∀ A : OSReconstructionAudit.OS 3, OSReconstructionAudit.originalGrowth A →
      ∃ Z : OSReconstructionAudit.Wightman 3, IntegrablePair A.S Z.W ∧
        OSReconstructionAudit.outputGrowth 3 Z.W := by
  constructor
  · intro h A growth
    obtain ⟨Z,hz,hb,_⟩ := h A growth
    exact ⟨Z,(integrable_pair_iff Z A.E0_linear).mp hz,hb⟩
  · intro h A growth
    obtain ⟨Z,hz,hb⟩ := h A growth
    have he := (integrable_pair_iff Z A.E0_linear).mpr hz
    exact ⟨Z,he,hb,fun V hv => wick_unique_of_pair hv he⟩

#print axioms patch_clear
#print axioms patch_integrable
#print axioms patch_eq
#print axioms separated_ext
#print axioms pair_iff
#print axioms BoundaryOf.same
#print axioms paired_patch_unique
#print axioms wick_unique_of_pair
#print axioms BoundaryOf.recognized
#print axioms regular_slices
#print axioms BoundaryOf.integrable
#print axioms Paired.integrable_of_nonzero
#print axioms Paired.zero
#print axioms integrable_pair_iff
#print axioms osii_reduction

end TensorWightman.OS.ScalarBridge
