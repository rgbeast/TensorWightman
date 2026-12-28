module

public import TensorWightman.LocalCyclicity

@[expose] public section

/-!
# Independent real spacetime windows at each argument

A scalar function of ordered lists is tested at one fixed sequence of
labels. Boundary uniqueness for a translated suffix suffices. Subtraction
can compare two different theories without identifying their Hilbert spaces.
The windows may be different, disjoint and arbitrarily small.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.Reeh
open Profile Reconstruction JointVacuum
open Corr (SpaceTest)
open Last (futureSet)

lemma Boundary.sub {c b : ℝ → ℂ} (hc : Boundary c) (hb : Boundary b) :
    Boundary (fun t => c t - b t) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using! hc.add (hb.mul (-1))

lemma Boundary.unique {c : ℝ → ℂ} (hc : Boundary c) (hv : ∀ᶠ t in 𝓝 0, c t = 0) :
    ∀ t, c t = 0 := by
  have hg : Growth c := by
    obtain ⟨f,_,⟨C,hC⟩,he⟩ := hc
    refine ⟨0,|C|+1,by positivity,fun t => ?_⟩
    rw [← he,pow_zero,mul_one]
    exact (hC _ (real_mem t)).trans ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one))
  have hd : Dense (testing c) := by
    intro z
    apply subset_closure
    change Boundary (fun t => ⟪z,c t⟫_ℂ)
    simp only [RCLike.inner_apply,mul_comm _ (conj z)]
    exact hc.mul (conj z)
  simpa only [RCLike.inner_apply,map_one,mul_one,one_mul] using!
    line_unique hg hd (1 : ℂ) (by simpa only [RCLike.inner_apply,map_one,mul_one,one_mul] using! hv)

variable {L : Type} [AddCommGroup L] [Module ℂ L] {n : ℕ}

/-- The precise scalar hypotheses needed for local determination. -/
structure SuffixBoundary (c : Words L → ℂ) : Prop where
  slot : ∀ l r i, ∃ F : SpaceTest →L[ℂ] ℂ, ∀ f, c (l ++ (i,f)::r) = F f
  boundary : ∀ l r (x a : H4), a ∈ futureSet →
    Boundary (fun t : ℝ => c (l ++ shiftWord (x+t • a) r))

namespace SuffixBoundary
variable {c b : Words L → ℂ}

theorem of_model {S : Distributions L} {M : Model L} {R : Labels L} (h : M.Realizes S R) :
    SuffixBoundary S.words.W where
  slot := fun l r i => ⟨S.words.slot l r i,S.words.at_slot l r i⟩
  boundary := by
    intro l r x a ha
    have ht := h.spectrum.projected [] l r x ha
    simp only [h.cyclic.gram,Functionals.kernel,dagger,List.reverse_nil,List.map_nil,
      List.nil_append] at ht
    exact ht

omit [AddCommGroup L] [Module ℂ L] in
theorem sub (hc : SuffixBoundary c) (hb : SuffixBoundary b) :
    SuffixBoundary (fun l => c l - b l) where
  slot := by
    intro l r i
    obtain ⟨F,hF⟩ := hc.slot l r i
    obtain ⟨G,hG⟩ := hb.slot l r i
    exact ⟨F-G,fun f => congrArg₂ (·-·) (hF f) (hG f)⟩
  boundary := fun l r x a ha => (hc.boundary l r x a ha).sub (hb.boundary l r x a ha)

variable (hc : SuffixBoundary c)
include hc

omit [AddCommGroup L] [Module ℂ L] in
lemma translate (l r : Words L) {x : H4}
    (h : ∀ᶠ y in 𝓝 x, c (l ++ shiftWord y r) = 0) (z : H4) :
    c (l ++ shiftWord z r) = 0 := by
  have hp : Propagates (fun y => c (l ++ shiftWord y r)) :=
    fun y a ha => (hc.boundary l r y a ha).unique
  exact hp.everywhere h z

omit [AddCommGroup L] [Module ℂ L] in
lemma first (l : Words L) (j : L) (i : Fin n → L) {U : Set H4}
    (hu : IsOpen U) (hne : U.Nonempty)
    (h : ∀ g, Inside U g → ∀ f : Fin n → SpaceTest, c (l ++ (j,g)::wordAt i f) = 0)
    (g : SpaceTest) (f : Fin n → SpaceTest) :
    c (l ++ (j,g)::wordAt i f) = 0 := by
  obtain ⟨F,hF⟩ := hc.slot l (wordAt i f) j
  rw [hF]
  apply shifted_samples hu hne F _ g
  intro a ha z
  rw [← hF]
  let p := (j,a)::shiftWord (-z) (wordAt i f)
  have he : ∀ᶠ y in 𝓝 (0 : H4), c (l ++ shiftWord y p) = 0 := by
    filter_upwards [shift_inside hu ha] with y hy
    rw [show p = (j,a)::shiftWord (-z) (wordAt i f) from rfl,shift_cons,← word_add,shift_wordAt]
    exact h _ hy _
  have ht := hc.translate l p he z
  rw [show p = (j,a)::shiftWord (-z) (wordAt i f) from rfl,shift_cons,← word_add,add_neg_cancel,word_zero] at ht
  exact ht

omit [AddCommGroup L] [Module ℂ L] in
/-- The samples for each slot can start at an independently chosen scale. -/
theorem windows (l : Words L) (i : Fin n → L) (V : Fin n → Set H4) (N : Fin n → ℕ)
    (hv : ∀ k, IsOpen (V k)) (hne : ∀ k, (V k).Nonempty)
    (h : ∀ f : Fin n → SpaceTest, (∀ k, f k ∈ smears (V k) (N k)) →
      c (l ++ wordAt i f) = 0) (f : Fin n → SpaceTest) : c (l ++ wordAt i f) = 0 := by
  induction n generalizing l with
  | zero => exact h f (fun k => Fin.elim0 k)
  | succ n ih =>
    let j := i 0
    let w := Fin.tail i
    have h₁ (g : SpaceTest) (hg : g ∈ smears (V 0) (N 0)) (q : Fin n → SpaceTest) :
        c (l ++ (j,g)::wordAt w q) = 0 := by
      have he (u : Fin n → SpaceTest) (hu : ∀ k, u k ∈ smears (Fin.tail V k) (Fin.tail N k)) :
          c (l ++ [(j,g)] ++ wordAt w u) = 0 := by
        have hp : ∀ k, (Fin.cons g u : Fin (n+1) → SpaceTest) k ∈ smears (V k) (N k) := by
          intro k
          cases k using Fin.cases with
          | zero => exact hg
          | succ k => exact hu k
        have ht := h (Fin.cons g u) hp
        rw [wordAt_succ,Fin.cons_zero,Fin.tail_cons] at ht
        simpa only [List.append_assoc,List.cons_append,List.nil_append,j,w] using! ht
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using!
        ih (l ++ [(j,g)]) w (Fin.tail V) (Fin.tail N)
          (fun k => hv k.succ) (fun k => hne k.succ) he q
    have h₂ (g : SpaceTest) (hg : Inside (V 0) g) (q : Fin n → SpaceTest) :
        c (l ++ (j,g)::wordAt w q) = 0 := by
      obtain ⟨F,hF⟩ := hc.slot l (wordAt w q) j
      rw [hF]
      exact local_determine (N := N 0) (hv 0) F (fun b hb hs =>
        (hF b).symm.trans (h₁ b ⟨hb,hs⟩ q)) hg
    rw [wordAt_succ]
    exact hc.first l j w (hv 0) (hne 0) h₂ (f 0) (Fin.tail f)

end SuffixBoundary
end TensorWightman.QFT.Reeh
