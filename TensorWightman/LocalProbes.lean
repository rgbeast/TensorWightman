module

public import TensorWightman.LocalCyclicity
public import TensorWightman.OneFieldTests
public import TensorWightman.FixedShape

/-!
# A common local profile for spectral detection

Independent translates in the different slots test the whole representation.
One insertion without translations tests the subspace of a single label.
In the latter test an open positive-time window of Euclidean smearings gives
the same null sets. The results hold for all Borel subsets of four-momentum.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology MeasureTheory
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT
open Profile Wightman Reconstruction JointVacuum Cluster
open Corr (SpaceTest)

namespace JointVacuum.Model.Realizes
variable {L : Type} [AddCommGroup L] [Module ℂ L]
    {M : Model L} {D : Distributions L} {R : Labels L}
    (h : M.Realizes D R) {U V X Z B : Set H4} {G : Set L} {f : SpaceTest}

include h

lemma translation_labels : M.fields.system.Fixed := by
  intro x i
  change M.fields.onLabels (M.data.M.pureTranslation x) i = i
  rw [h.action, M.frame_move, R.onLabel_move]

lemma translates_one (v : L) :
    OneFieldSpectrum.Translates M.data (vectorSlot h.cyclic [] [] v) :=
  fun x g => (h.ket_translation x [(v,g)]).symm

/-- One unshifted wave test detects the null sets of the entire one-field
family, even if this label creates the zero subspace. -/
theorem one_field_null (hf : Reeh.WaveTest U f) (v : L) (hb : MeasurableSet B) :
    M.data.J.diagonal (M.ket [(v,f)]) B = 0 ↔
      ∀ g, M.data.J.diagonal (M.ket [(v,g)]) B = 0 :=
  (h.translates_one v).diagonal hf hb

/-- The same wave test works in every positive Euclidean time window.
No Hermiticity or nonzero-vector condition on the label is needed. -/
theorem one_field_window (hf : Reeh.WaveTest U f) (v : L) (hb : MeasurableSet B)
    (ho : IsOpen V) (hn : V.Nonempty) (hp : ∀ x ∈ V, ReflectionBump.positive x) :
    M.data.J.diagonal (M.ket [(v,f)]) B = 0 ↔
      ∀ g, OneFieldTests.Bump V g →
        M.data.J.diagonal (ReflectedState.vector M v g) B = 0 := by
  simp only [Wightman.FieldsOn.null_projection M.data hb]
  rw [OneFieldTests.test_iff M h.translation_labels v _ ho hn hp]
  exact (h.translates_one v).null_iff hf hb

/-- Every Borel projection can be tested on the sample words. -/
theorem sample_null (hg : Submodule.span ℂ G = ⊤) (hd : Dense Z)
    (ho : IsOpen X) (hn : X.Nonempty) (hf : ∀ p, Reeh.response p f ≠ 0)
    (hb : MeasurableSet B) :
    M.data.J.projection B = 0 ↔
      ∀ w : Words L, Sample G (FixedShape.shifts f (X ∩ Z)) w →
        M.data.J.diagonal (M.ket w) B = 0 := by
  simp only [Wightman.FieldsOn.null_projection M.data hb]
  constructor
  · intro he w _
    rw [he]
    rfl
  · intro he
    exact (FixedShape.total h.spectrum hg hd ho hn hf).annihilates
      (fun w => he w.1 w.2)

/-- Choose the shape and window before the spectral sets. The same wave
test serves all labels and the countable family of local words. -/
theorem local_detector (hg : Submodule.span ℂ G = ⊤) (hc : G.Countable)
    (hd : Dense Z) (hz : Z.Countable) (ho : IsOpen U) (hn : U.Nonempty) :
    ∃ (r : ℝ) (b : SpaceTest) (Y : Set H4), 0 < r ∧ Reeh.WaveTest (Metric.ball 0 r) b ∧
      IsOpen Y ∧ Y.Nonempty ∧
      {w : Words L | Sample G (FixedShape.shifts b (Y ∩ Z)) w}.Countable ∧
      (∀ w, Sample G (FixedShape.shifts b (Y ∩ Z)) w → Reeh.Localized U w) ∧
      (∀ B, MeasurableSet B → (M.data.J.projection B = 0 ↔
        ∀ w, Sample G (FixedShape.shifts b (Y ∩ Z)) w →
          M.data.J.diagonal (M.ket w) B = 0)) ∧
      (∀ v B, MeasurableSet B → ∀ V, IsOpen V → V.Nonempty →
        (∀ x ∈ V, ReflectionBump.positive x) →
          (M.data.J.diagonal (M.ket [(v,b)]) B = 0 ↔
            ∀ g, OneFieldTests.Bump V g →
              M.data.J.diagonal (ReflectedState.vector M v g) B = 0)) := by
  obtain ⟨r,b,Y,hr,hb,hy,hn',ht,hi,hf,_⟩ := FixedShape.local_family ho hn hd hz
  exact ⟨r,b,Y,hr,hb,hy,hn',Reeh.countable_words hc ht,fun _ hw a ha => hi _ (hw a ha).2,
    fun _ => h.sample_null hg hd hy hn' hf,fun v _ he _ => h.one_field_window hb v he⟩

/-- A finite scalar control measure for the joint spectrum, obtained from
the countable collection of diagonal measures of local sample words. -/
theorem local_control (hg : Submodule.span ℂ G = ⊤) (hc : G.Countable)
    (hd : Dense Z) (hz : Z.Countable) (ho : IsOpen U) (hn : U.Nonempty) :
    ∃ (r : ℝ) (b : SpaceTest) (Y : Set H4), 0 < r ∧ Reeh.WaveTest (Metric.ball 0 r) b ∧
      IsOpen Y ∧ Y.Nonempty ∧
      (∀ w, Sample G (FixedShape.shifts b (Y ∩ Z)) w → Reeh.Localized U w) ∧
      ∃ μ : Measure H4, IsFiniteMeasure μ ∧
        (∀ B, MeasurableSet B → (μ B = 0 ↔ M.data.J.projection B = 0)) ∧
        (∀ B, MeasurableSet B → (μ B = 0 ↔
          ∀ w, Sample G (FixedShape.shifts b (Y ∩ Z)) w →
            M.data.J.diagonal (M.ket w) B = 0)) := by
  obtain ⟨r,b,Y,hr,hb,hy,hn',ht,hi,he,_⟩ := h.local_detector hg hc hd hz ho hn
  let I := {w : Words L | Sample G (FixedShape.shifts b (Y ∩ Z)) w}
  let : Countable I := ht
  let ν (i : I) := M.data.J.diagonal (M.ket i.val)
  let : ∀ i, IsFiniteMeasure (ν i) := fun i => M.data.J.finite (M.ket i.val)
  obtain ⟨μ,hm,h₁,h₂⟩ := exists_isFiniteMeasure_absolutelyContinuous (Measure.sum ν)
  have zero (B : Set H4) (hs : MeasurableSet B) :
      μ B = 0 ↔ ∀ w, Sample G (FixedShape.shifts b (Y ∩ Z)) w →
        M.data.J.diagonal (M.ket w) B = 0 := by
    have eq : μ B = 0 ↔ Measure.sum ν B = 0 := ⟨fun e => h₁ e,fun e => h₂ e⟩
    rw [eq,Measure.sum_apply _ hs,ENNReal.tsum_eq_zero]
    exact ⟨fun e w hw => e ⟨w,hw⟩,fun e i => e i.val i.property⟩
  exact ⟨r,b,Y,hr,hb,hy,hn',hi,μ,hm,
    fun B hs => (zero B hs).trans (he B hs).symm,zero⟩

end JointVacuum.Model.Realizes
end TensorWightman.QFT
