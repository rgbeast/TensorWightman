module

public import TensorWightman.Uniqueness

@[expose] public section

/-! Consequences for a tensor multiplet. -/
section
/-! An external application of the tensor field interface in four spacetime dimensions.
All inputs are vacuum words, their symmetry and support conditions, and the component
law. No stress tensor, conserved current, Ward identity or mass cut is assumed. -/
set_option autoImplicit false
noncomputable section
open Function Set
open scoped Real InnerProductSpace
open TensorWightman TensorWightman.Profile TensorWightman.QFT TensorWightman.QFT.Reconstruction
open TensorWightman.QFT.Multi
open Tube
open TensorWightman.QFT.Fields (Args turn)

namespace TensorWightman.TensorExample

variable {L : Type} [AddCommGroup L] [Module ℂ L]
    {W : Functionals L} {R : Labels L} {Tag : Type} {rank : Tag → ℕ}
    (h : Conditions W R) (C : Components W R rank) {n : ℕ}

/-- Convert the component labels into a multiplet on the reconstructed domain. -/
def fields := (Functionals.components h C).family

lemma translations : (Functionals.observables h).system.Fixed :=
  fun x i => R.onLabel_move x i

/-- Polarization and species are part of every argument. Use at distinct points. -/
def S (u : Fin n → Args rank) (x : Points n) : ℂ :=
  (fields h C).schwinger u x

theorem analytic (u : Fin n → Args rank) :
    AnalyticOnNhd ℝ (S h C u) {x | Injective x} :=
  (fields h C).schwinger_analytic (translations h) u

theorem symmetric (u : Fin n → Args rank) (p : Equiv.Perm (Fin n)) (x : Points n) :
    S h C (u ∘ p) (x ∘ p) = S h C u x :=
  (fields h C).schwinger_perm (translations h) u p x

theorem translate (u : Fin n → Args rank) {x : Points n} (hx : Injective x) (v : Four) :
    S h C u (fun i => x i + v) = S h C u x :=
  (fields h C).schwinger_translate (translations h) u hx v

/-- Both the point and its tensor polarization participate in the rotation law. -/
theorem rotate (a : Axis) (t : ℝ) (u : Fin n → Args rank) {x : Points n} (hx : Injective x) :
    S h C u (a.rotate x t) = S h C (turn a t ∘ u) x :=
  (fields h C).schwinger_rotate (translations h) a t u hx

/-- Configurations may have different numbers of events and include equal times.
The reflection acts on the field indices as well as the spacetime arguments. -/
theorem time_positive {I : Type} (F : I → Config rank) (hf : ∀ i, Upper (F i)) :
    KernelPositive (fun i j => (fields h C).evaluate (theta (F i) + F j)) := by
  have he : (fun i j => (fields h C).evaluate (theta (F i) + F j)) =
      (fun i j => ⟪(fields h C).os (F i),(fields h C).os (F j)⟫_ℂ) :=
    funext fun i => funext fun j =>
      ((fields h C).os_gram (translations h) (hf i) (hf j)).symm
  rw [he]
  exact Original.positive (fun i => (fields h C).os (F i))

/-- The same Schwinger function gives positivity for each spatial normal. -/
theorem spatial_positive {I : Type} (a : Axis) (F : I → Config rank)
    (hf : ∀ i, Ahead a (F i)) :
    KernelPositive (fun i j => (fields h C).evaluate (rho a (F i) + F j)) := by
  have he : (fun i j => (fields h C).evaluate (rho a (F i) + F j)) =
      (fun i j => ⟪(fields h C).axisState a (F i),(fields h C).axisState a (F j)⟫_ℂ) :=
    funext fun i => funext fun j =>
      ((fields h C).axis_gram (translations h) (hf i) (hf j)).symm
  rw [he]
  exact Original.positive (fun i => (fields h C).axisState a (F i))

end TensorWightman.TensorExample
end
end
