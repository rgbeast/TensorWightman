module

public import TensorWightman.GapCriterion
public import TensorWightman.LocalDetermination

@[expose] public section

/-!
# Local uniqueness before clustering

The one-dimensional analytic boundary property of shifted suffixes
uses translation covariance, positivity and the forward spectrum of
the cyclic word vectors. Uniqueness of the vacuum is unnecessary.
-/

noncomputable section
open Set Function Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT
open Profile Reconstruction JointVacuum
open Fields (Index)
open TensorLabels (Space component)

namespace Cluster.Basic
variable {L : Type} [AddCommGroup L] [Module ℂ L] {W : Functionals L} {R : Labels L}

theorem suffix_boundary (h : Basic W R) : Reeh.SuffixBoundary W.W where
  slot := fun l r i => ⟨W.slot l r i,W.at_slot l r i⟩
  boundary := by
    intro l r x a ha
    let V := W.space.vectors
    have hs : Reeh.Spectrum (V.motion h.covariant) V :=
      ⟨h.system.translate,h.forward⟩
    have ht := hs.projected [] l r x ha
    simp only [V.gram,Functionals.kernel,dagger,List.reverse_nil,List.map_nil,
      List.nil_append] at ht
    exact ht

end Cluster.Basic

namespace ComponentData.Kinematics
variable {Tag A : Type} {r : Tag → ℕ} {s : A → ℕ}
    {D B : Kernels r} {C : Kernels s} {n : ℕ} {U : Set (Positions n)} {N : ℕ}

theorem suffix (h : Kinematics D) (i : Fin n → Index r) : HasSuffixBoundary (D i) := by
  refine ⟨Space r,_,component ∘ i,h.basic.suffix_boundary,?_⟩
  intro f
  rw [Distributions.on_product,Data.recovers]
  rfl

theorem local_component (h : Kinematics D) (k : Kinematics C)
    (i : Fin n → Index r) (j : Fin n → Index s) (hu : IsOpen U) (hne : U.Nonempty) :
    (∀ F ∈ localTests U N, D i F = C j F) ↔ D i = C j :=
  ⟨(h.suffix i).determine (k.suffix j) hu hne,fun he _ _ => by rw [he]⟩

theorem local_iff (h : Kinematics D) (k : Kinematics B) : SameLocal D B ↔ @D = @B := by
  constructor
  · intro he
    funext n i
    obtain ⟨V,M,hv,hn,e⟩ := he i
    exact (h.local_component k i i hv hn (N := M)).mp e
  intro he
  subst B
  exact fun _ => ⟨univ,0,isOpen_univ,univ_nonempty,fun _ _ => rfl⟩

end ComponentData.Kinematics
end TensorWightman.QFT
