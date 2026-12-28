module

public import TensorWightman.ReflectedLimits

@[expose] public section

/-!
# Bounds and weak convergence at finite order

Cauchy–Schwarz on the positive word kernel bounds every product of
order at most twice the degree from diagonal products at that degree
and below. No distribution above the requested order enters the bounds.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.ComponentData
open Profile Tube JointVacuum Reconstruction
open Fields (Index)
open Corr (SpaceTest)
open Schwartz (BoundedAt)

variable {I : Type} {Tag : Type} {r : Tag → ℕ} {A : I → Kernels r}
    {L H : Filter I} {D : Kernels r} {d e : ℕ}

def ProductBoundsThrough (A : I → Kernels r) (d : ℕ) : Prop :=
  ∀ {n : ℕ}, n ≤ d → ∀ (i : Fin n → Index r) (f : Fin n → SpaceTest),
    BoundedAt (fun k => A k i) (product f)

def DiagonalThrough (A : I → Kernels r) (d : ℕ) : Prop :=
  ∀ l : ComponentList r, l.length ≤ d →
    ∃ C : ℝ, ∀ k, (read (A k) (adjointList l ++ l)).re ≤ C

theorem ProductBounds.through (h : ProductBounds A) (d : ℕ) :
    ProductBoundsThrough A d := fun _ i => h i

theorem DiagonalBounds.through (h : DiagonalBounds A) (d : ℕ) :
    DiagonalThrough A d := fun l _ => h l

theorem ProductBoundsThrough.diagonal (h : ProductBoundsThrough A (2*d)) :
    DiagonalThrough A d := by
  intro l hl
  have hn : (adjointList l ++ l).length ≤ 2*d := by
    rw [List.length_append,adjointList,List.length_map,List.length_reverse]
    omega
  let p := adjointList l ++ l
  obtain ⟨C,hC⟩ := h hn (fun j => (p.get j).1) (fun j => (p.get j).2)
  exact ⟨C,fun k => (Complex.re_le_norm _).trans (hC k)⟩

lemma Data.word_gram (X : Data r) (l m : ComponentList r) :
    ⟪X.distributions.words.space.vectors.ket (liftList l),
      X.distributions.words.space.vectors.ket (liftList m)⟫_ℂ =
      read X.D (adjointList l ++ m) := by
  rw [← Testing.read_eq X,lift_append,lift_adjoint]
  exact X.distributions.words.space.vectors.gram _ _

lemma Data.diagonal_word (X : Data r) (p : ComponentList r) :
    (read X.D (adjointList p ++ p)).re =
      ‖X.distributions.words.space.vectors.ket (liftList p)‖^2 := by
  rw [← X.word_gram,inner_self_eq_norm_sq_to_K]
  change ((↑‖X.distributions.words.space.vectors.ket (liftList p)‖ : ℂ)^2).re = _
  rw [← Complex.ofReal_pow,Complex.ofReal_re]

/-- Word positivity suffices for the two-block estimate. -/
theorem Data.pair_bound (X : Data r) (l m : ComponentList r) :
    ‖read X.D (adjointList l ++ m)‖ ^ 2 ≤
      (read X.D (adjointList l ++ l)).re * (read X.D (adjointList m ++ m)).re := by
  rw [← X.word_gram,X.diagonal_word,X.diagonal_word,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) _

theorem DiagonalThrough.products (h : DiagonalThrough A d)
    (ha : ∀ k, Kinematics (A k)) : ProductBoundsThrough A (2*d) := by
  intro n hn i f
  let l := wordAt i f
  have hl : l.length = n := List.length_ofFn
  have ha' : (adjointList (l.take d)).length ≤ d := by
    rw [adjointList,List.length_map,List.length_reverse,List.length_take]
    exact min_le_left _ _
  have hb : (l.drop d).length ≤ d := by rw [List.length_drop,hl]; omega
  obtain ⟨B,hB⟩ := h _ ha'
  obtain ⟨C,hC⟩ := h _ hb
  refine ⟨Real.sqrt (B*C),fun k => Real.le_sqrt_of_sq_le ?_⟩
  have hzero (p : ComponentList r) : 0 ≤ (read (A k) (adjointList p ++ p)).re := by
    change 0 ≤ (read (ha k).data.D (adjointList p ++ p)).re
    rw [(ha k).data.diagonal_word]
    exact sq_nonneg _
  have hm := (ha k).data.pair_bound (adjointList (l.take d)) (l.drop d)
  have hh := hm.trans (mul_le_mul (hB k) (hC k) (hzero _) ((hzero _).trans (hB k)))
  rw [adjoint_twice,List.take_append_drop] at hh
  rw [← read_wordAt]
  exact hh

theorem diagonal_through_iff (ha : ∀ k, Kinematics (A k)) (d : ℕ) :
    DiagonalThrough A d ↔ ProductBoundsThrough A (2*d) :=
  ⟨fun h => h.products ha,fun h => h.diagonal⟩

theorem DiagonalBounds.products_of_kinematics (h : DiagonalBounds A)
    (ha : ∀ k, Kinematics (A k)) : ProductBounds A := by
  intro n i f
  exact DiagonalThrough.products (h.through n) ha (by omega : n ≤ 2*n) i f

theorem ProductBounds.diagonal (h : ProductBounds A) : DiagonalBounds A :=
  fun l => ProductBoundsThrough.diagonal (h.through (2*l.length)) l le_rfl

namespace WeakLimitThrough
variable (w : WeakLimitThrough A L D d)
include w

theorem mono (he : e ≤ d) : WeakLimitThrough A L D e :=
  fun hn i F => w (hn.trans he) i F

theorem along (h : H ≤ L) : WeakLimitThrough A H D d :=
  fun hn i F => (w hn i F).mono_left h

theorem packets (p : TestPacket r) (hp : p.size ≤ d) :
    Tendsto (fun k => packetEval (A k) p) L (𝓝 (packetEval D p)) :=
  w hp p.labels p.test

theorem lists (p : ComponentList r) (hp : p.length ≤ d) :
    Tendsto (fun k => read (A k) p) L (𝓝 (read D p)) :=
  w hp (fun j => (p.get j).1) (product (fun j => (p.get j).2))

theorem squares {J : Type} [Fintype J] {p : J → ComponentList r}
    (hp : ∀ i j, (p i).length + (p j).length ≤ d) (c : J → ℂ) :
    Tendsto (fun k => squareNorm (A k) p c) L (𝓝 (squareNorm D p c)) := by
  unfold squareNorm
  refine tendsto_finsetSum _ fun i _ => Tendsto.const_mul _
    (tendsto_finsetSum _ fun j _ => Tendsto.const_mul _ (w.lists _ ?_))
  simpa only [List.length_append,adjointList,List.length_map,List.length_reverse] using! hp i j

end WeakLimitThrough

end TensorWightman.QFT.ComponentData
