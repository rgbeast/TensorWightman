module

public import TensorWightman.TensorReconstruction
public import TensorWightman.ReehSchlieder

@[expose] public section

/-!
# Local cyclicity and separability

Every nonempty open region already generates a dense set of states.
For a countable set of generating components a countable family of
localized test words suffices. In particular the Hilbert space of a
finite or countable tensor multiplet is separable.
-/

noncomputable section
open Function Set Filter Topology TopologicalSpace
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT
open Profile Wightman Reconstruction JointVacuum

namespace JointVacuum.Model.Realizes
variable {L : Type} [AddCommGroup L] [Module ℂ L]
    {M : Model L} {S : Distributions L} {R : Labels L}
    (h : M.Realizes S R) {U : Set H4} {G : Set L}

theorem spectrum : Reeh.Spectrum M.data.M h.cyclic where
  move := h.ket_translation
  forward p := h.word_spectrum p p

include h in
theorem reeh_schlieder (hu : IsOpen U) (hne : U.Nonempty) :
    Last.Total (fun p : {p : Words L // Reeh.Localized U p} => M.ket p.1) :=
  h.spectrum.reeh_schlieder hu hne

include h in
theorem local_samples (hu : IsOpen U) (hne : U.Nonempty)
    (hg : Submodule.span ℂ G = ⊤) (N : ℕ) :
    Last.Total (fun p : Reeh.selected G U N => M.ket p.1) :=
  h.spectrum.sampled_total hu hne hg N

include h in
theorem separable (hg : Submodule.span ℂ G = ⊤) (hc : G.Countable) :
    SeparableSpace M.Space := by
  let : Countable (Reeh.selected G univ 0) := Reeh.countable_selected hc _ _
  have ht := h.local_samples isOpen_univ univ_nonempty hg 0
  have hd : Dense (Submodule.span ℂ (range (fun p : Reeh.selected G univ 0 =>
      M.ket p.1)) : Set M.Space) := ht
  exact hd.isSeparable_iff.mp ((countable_range _).isSeparable.span)

include h in
theorem local_excitation (hu : IsOpen U) (hne : U.Nonempty)
    (hg : Submodule.span ℂ G = ⊤) (N : ℕ) : S.words.Excited ↔
    ∃ p ∈ Reeh.selected G U N, S.words.W (dagger S.A p ++ p) ≠
      conj (S.words.W p) * S.words.W p :=
  h.spectrum.excited hu hne hg N

include h in
theorem separating {I : Type} [Fintype I] {p : I → Words L} {c : I → ℂ}
    (hp : ∀ i, Cluster.Compact (p i)) (hz : ∑ i, c i • M.ket (p i) = 0) (q : Words L) :
    ∑ i, c i • M.ket (p i ++ q) = 0 := by
  apply h.cyclic.test
  intro l
  rw [inner_zero_right,inner_sum]
  have he := h.spectrum.separating h.word_local hp (c := c) hz (dagger S.A l) q
  simp only [Reeh.matrix,List.append_assoc] at he
  change (∑ i, ⟪h.cyclic.ket l,c i • h.cyclic.ket (p i ++ q)⟫_ℂ) = 0
  simp only [inner_smul_right,h.cyclic.gram,Functionals.kernel]
  exact he

end JointVacuum.Model.Realizes

namespace ComponentData.Data
open TensorLabels (Space component)
variable {Tag : Type} {r : Tag → ℕ} {X : Data r} {M : Model (Space r)}

theorem Represents.separable [Countable Tag] (h : X.Represents M) :
    SeparableSpace M.Space :=
  h.realizes.separable (TensorLabels.span r) (countable_range component)

theorem separable [Countable Tag] (h : X.Axioms) :
    SeparableSpace (model h).Space := (represents h).separable

end ComponentData.Data
end TensorWightman.QFT
