module

public import TensorWightman.AbsoluteValues
public import TensorWightman.ForwardLimits

@[expose] public section

/-!
# Intrinsic forward extensions

Representatives outside the tube do not enter the comparison.
For a specified spectral distribution one ray of compact boundary
tests suffices to recognize the entire extension, including growth
on compact sets of heights and all Schwartz boundary limits.
-/

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Real

namespace TensorWightman.QFT.Forward
open Profile Tube JointVacuum
open Corr (SpaceTest)
open Schwartz (BoundedAt)

variable {n : ℕ} {J : Set (Fin n)} {T : Functional n} {G H : ComplexPoints n → ℂ}

theorem Extension.congr (h : Extension J T G) (e : EqOn G H (domain J)) :
    Extension J T H := by
  refine ⟨h.holomorphic.congr e.symm,?_,?_⟩
  · obtain ⟨N,hN⟩ := h.growth
    refine ⟨N,fun K hk he => ?_⟩
    obtain ⟨C,hC,hb⟩ := hN _ hk he
    exact ⟨C,hC,fun x y hy => by rw [← e (point_mem x (he hy))]; exact hb x y hy⟩
  intro f y hy
  apply (h.boundary f _ hy).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact integral_congr_ae (ae_of_all _ fun x =>
    congrArg (fun z => z * f x) (e (point_mem x (directions_smul hy hs))))

theorem Supported.extension_iff (h : Supported J T) {y : RealPoints n} (hy : y ∈ Directions J) :
    Extension J T G ↔ DifferentiableOn ℂ G (domain J) ∧ Trace G y T :=
  ⟨fun g => ⟨g.holomorphic,g.trace hy⟩,
    fun g => h.extension.congr (h.identify g.1 hy g.2).symm⟩

theorem Supported.representative_iff (h : Supported J T) :
    Extension J T G ↔ EqOn G (kernel J T) (domain J) :=
  ⟨fun g => g.unique h.extension,fun g => h.extension.congr g.symm⟩

variable {I : Type} {A : I → Functional n} {L : Filter I} {g : I → ComplexPoints n → ℂ}

theorem extension_limit_iff (hb : ∀ f : Fin n → SpaceTest, BoundedAt A (product f))
    (ha : ∀ i, Supported J (A i)) (ht : Supported J T)
    (he : ∀ i, Extension J (A i) (g i)) (hk : Extension J T G) :
    TendstoLocallyUniformlyOn g G L (domain J) ↔
      ∀ F, Tendsto (fun i => A i F) L (𝓝 (T F)) := by
  have eq (i : I) := (he i).unique (ha i).extension
  have e := hk.unique ht.extension
  rw [← locally_uniform_iff hb (Eventually.of_forall ha) ht]
  exact ⟨fun h => (h.congr eq).congr_right e,
    fun h => (h.congr fun i => (eq i).symm).congr_right e.symm⟩

end TensorWightman.QFT.Forward
