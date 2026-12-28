module

public import TensorWightman.FrameTube
public import TensorWightman.TubeReconstruction

@[expose] public section

/-!
# Poincaré pullback of a weak trace

A finite linear combination of transformed functions has the matching
combination of the pullbacks of its boundary distributions.
-/

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Real

namespace TensorWightman.QFT.Forward
open Profile Tube JointVacuum Reconstruction
open Scalar.TimeFirst (Test transport)

variable {n : ℕ} {J : Set (Fin n)} {y : RealPoints n} {G : ComplexPoints n → ℂ} {T : Functional n}

def frameTest (g : Frame) (f : Test n) : Test n :=
  (transport n).symm (act n g (transport n f))

lemma frame_integrand (g : Frame) (f : Test n) (G : ComplexPoints n → ℂ) (x y : RealPoints n) :
    G (frameMap g (point x y)) * f x =
      G (point (affine g x) (linearPart g n y)) * frameTest g f (affine g x) := by
  rw [frame_point,frameTest,affine_pull]

theorem Regular.frame_integrable (h : Regular J G) (g : Frame) (hy : y ∈ Directions J)
    (f : Test n) : Integrable (fun x => G (frameMap g (point x y)) * f x) := by
  have hv := linear_directions g hy
  obtain ⟨C,N,_,hb⟩ := h.growth _ (isCompact_singleton (x := linearPart g n y))
    (singleton_subset_iff.mpr hv)
  have he := Schwartz.polynomial_integrable volume
    (slice_continuous h.holomorphic.continuousOn hv) (fun x => hb x _ (mem_singleton _))
    (frameTest g f)
  simp_rw [frame_integrand g f G]
  exact ((affine_volume g n).integrable_comp he.aestronglyMeasurable).mpr he

theorem Represents.frame_limit (h : Represents J G T) (g : Frame) (hy : y ∈ Directions J)
    (f : Test n) :
    Tendsto (evaluate (G ∘ frameMap g) y f) (𝓝[>] 0) (𝓝 (T (act n g (transport n f)))) := by
  have ht := h.boundary.ray (linear_directions g hy) (frameTest g f)
  rw [frameTest,(transport n).apply_symm_apply] at ht
  apply ht.congr'
  filter_upwards with t
  simp only [evaluate,Function.comp_apply,frame_integrand g f G,_root_.map_smul]
  exact (affine_integral g (fun x => G (point x (t • linearPart g n y)) *
    frameTest g f x)).symm

variable {I : Type} [Fintype I] {A : I → Functional n} {F : I → ComplexPoints n → ℂ}

def frameSum (g : Frame) (c : I → ℂ) (F : I → ComplexPoints n → ℂ) (z : ComplexPoints n) :=
  ∑ i, c i * F i (frameMap g z)

theorem frame_holomorphic (h : ∀ i, Represents J (F i) (A i)) (g : Frame) (c : I → ℂ) :
    DifferentiableOn ℂ (frameSum g c F) (domain J) :=
  DifferentiableOn.fun_sum (u := Finset.univ) (A := fun i z => c i * F i (frameMap g z)) fun i _ =>
    ((h i).extension.holomorphic.comp (frame_differentiable g n).differentiableOn
      (frame_domain g)).const_mul _

theorem frame_limit (h : ∀ i, Represents J (F i) (A i)) (g : Frame) (c : I → ℂ)
    (hy : y ∈ Directions J) (f : Test n) :
    Tendsto (evaluate (frameSum g c F) y f) (𝓝[>] 0)
      (𝓝 (∑ i, c i * A i (act n g (transport n f)))) := by
  refine (tendsto_finsetSum _ (fun i _ => ((h i).frame_limit g hy f).const_mul (c i))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hb (i) (_ : i ∈ Finset.univ) :=
    ((h i).extension.regular.frame_integrable g (directions_smul hy ht) f).const_mul (c i)
  simp only [evaluate,comp_apply,frameSum,Finset.sum_mul,mul_assoc]
  rw [integral_finsetSum _ hb]
  simp only [integral_const_mul]

theorem frame_iff (h : ∀ i, Represents J (F i) (A i)) (k : Represents J G T)
    (g : Frame) (c : I → ℂ) :
    EqOn (frameSum g c F) G (domain J) ↔
      ∀ f, (∑ i, c i * A i (act n g f)) = T f := by
  obtain ⟨y,hy⟩ := directions_nonempty J
  constructor
  · intro e f
    obtain ⟨u,rfl⟩ := (transport n).surjective f
    refine tendsto_nhds_unique ((frame_limit h g c hy u).congr' ?_) (k.boundary.ray hy u)
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact integral_congr_ae (ae_of_all _ fun x =>
      congrArg (fun z => z * u x) (e (point_mem x (directions_smul hy ht))))
  intro e
  have he : FullTrace (frameSum g c F) y T := fun f => by
    rw [← e]
    exact frame_limit h g c hy f
  exact Trace.unique (fun f _ => he f) (k.extension.trace hy) hy
    (frame_holomorphic h g c) k.extension.holomorphic

end TensorWightman.QFT.Forward
