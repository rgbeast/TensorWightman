module

public import TensorWightman.UniformSchwartz

@[expose] public section

/-!
# Pointwise boundedness on products controls all joint tests

The induction collects scalar bilinear pairings into a single pairing
with values in bounded sequences. The Banach-valued kernel theorem
extends this pairing to joint Schwartz tests in all variables.
-/

noncomputable section
open Function Filter Set Topology
open scoped Real BoundedContinuousFunction

namespace TensorWightman.QFT
open Profile Tube Schwartz
open Modulation (Test)
open Corr (SpaceTest)

variable {n : ℕ}

namespace Lists

theorem tensor_bound (T : ℕ → RawTest (n+1) →L[ℂ] ℂ)
    (h : ∀ f : Test, ∀ G : RawTest n,
      BoundedAt T (pack n (Tests.tensor f G))) : ∀ F, BoundedAt T F := by
  let R (f : Test) (i : ℕ) := ((T i).comp (pack n)).comp (Tests.tensorRight f)
  let L (G : RawTest n) (i : ℕ) := ((T i).comp (pack n)).comp (Tests.tensorLeft G)
  have hr (f : Test) : ∀ G, BoundedAt (R f) G := h f
  have hl (G : RawTest n) : ∀ f, BoundedAt (L G) f := fun f => h f G
  choose B hB using fun f => collect (R f) (hr f)
  have eval (f : Test) (G : RawTest n) (i : ℕ) :
      B f G i = T i (pack n (Tests.tensor f G)) := hB f G i
  let A : Tests.Pairing Four (Points n) Sequences := {
    A := {
      toFun := B
      map_add' := by
        intro f g
        apply ContinuousLinearMap.ext
        intro G
        apply BoundedContinuousFunction.ext
        intro i
        change B (f+g) G i = B f G i + B g G i
        rw [eval,eval,eval]
        exact map_add (L G i) f g
      map_smul' := by
        intro c f
        apply ContinuousLinearMap.ext
        intro G
        apply BoundedContinuousFunction.ext
        intro i
        change B (c • f) G i = c • B f G i
        rw [eval,eval]
        exact _root_.map_smul (L G i) c f }
    first := by
      intro G
      obtain ⟨C,hC⟩ := collect (L G) (hl G)
      refine C.continuous.congr (fun f => ?_)
      apply BoundedContinuousFunction.ext
      intro i
      exact (hC f i).trans (eval f G i).symm }
  let W := (A.jointMap coords).comp (peel n)
  have he (i : ℕ) : (BoundedContinuousFunction.evalCLM ℂ i).comp W = T i := by
    apply Lists.ext
    intro f
    rw [simple]
    change (A.jointMap coords (peel n (pack n (Tests.tensor (f 0) (simple (Fin.tail f)))))) i = _
    rw [peel_pack,Tests.Pairing.jointMap_tensor]
    exact eval _ _ _
  intro F
  refine ⟨‖W F‖,fun i => ?_⟩
  rw [← he i]
  exact (W F).norm_coe_le_norm i

theorem simple_bound (T : ℕ → RawTest n →L[ℂ] ℂ)
    (h : ∀ f : Fin n → Test, BoundedAt T (simple f)) : ∀ F, BoundedAt T F := by
  induction n with
  | zero =>
    intro F
    let f : Fin 0 → Test := 0
    obtain ⟨C,hC⟩ := h f
    refine ⟨‖F 0‖ * C,fun i => ?_⟩
    conv_lhs => rw [empty_eval F f,_root_.map_smul,norm_smul]
    exact mul_le_mul_of_nonneg_left (hC i) (norm_nonneg _)
  | succ n ih =>
    apply tensor_bound T
    intro f
    let R (i : ℕ) := ((T i).comp (pack n)).comp (Tests.tensorRight f)
    have hr (g : Fin n → Test) : BoundedAt R (simple g) := by
      have hh := h (Fin.cons f g)
      rw [simple_cons] at hh
      exact hh
    exact ih R hr

end Lists

namespace JointVacuum

theorem sequence_product_bound (T : ℕ → JointTest n →L[ℂ] ℂ)
    (h : ∀ f : Fin n → SpaceTest, BoundedAt T (product f)) :
    ∀ F, BoundedAt T F := by
  let U (i : ℕ) := (T i).comp (toPosition n).toContinuousLinearMap
  have hu (g : Fin n → Test) : BoundedAt U (Lists.simple g) := by
    change BoundedAt T (toPosition n (Lists.simple g))
    rw [position_simple]
    exact h _
  intro F
  have hh := Lists.simple_bound U hu (toMomentum n F)
  change BoundedAt T (toPosition n (toMomentum n F)) at hh
  rwa [position_momentum] at hh

/-- Uniformity for an arbitrary family follows by testing the sequence
that would witness unboundedness on any fixed joint test. -/
theorem product_bound {I : Type} (T : I → JointTest n →L[ℂ] ℂ)
    (h : ∀ f : Fin n → SpaceTest, BoundedAt T (product f)) :
    ∀ F, BoundedAt T F := by
  intro F
  by_contra hn
  unfold BoundedAt at hn
  push Not at hn
  choose φ hφ using fun k : ℕ => hn (k : ℝ)
  have hb (f : Fin n → SpaceTest) : BoundedAt (fun k => T (φ k)) (product f) := by
    obtain ⟨C,hC⟩ := h f
    exact ⟨C,fun k => hC (φ k)⟩
  obtain ⟨C,hC⟩ := sequence_product_bound _ hb F
  obtain ⟨k,hk⟩ := exists_nat_gt C
  exact (not_le_of_gt (hk.trans (hφ k))) (hC k)

end JointVacuum
end TensorWightman.QFT
