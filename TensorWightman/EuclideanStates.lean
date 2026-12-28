module

public import TensorWightman.RationalDetermination

@[expose] public section

/-!
# Totality of rational Euclidean point vectors

One open region per component tuple inside the strict positive-time
chamber suffices. The points need not cover large times or approach a
time coincidence. Arity zero uses the unique empty tuple.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT
open Profile Tube Multi JointVacuum
open ComponentData (RationalPoints embed sample_sequence)
open Fields (Index basis)

namespace EuclideanStates

variable {n : ℕ}

theorem delta_injective (n : ℕ) : Injective (delta n) := by
  intro x y h
  cases n with
  | zero => exact Subsingleton.elim _ _
  | succ n =>
    change jump x = jump y at h
    funext k
    induction k using Fin.induction with
    | zero => simpa only [jump_zero] using! congrFun h 0
    | succ k ih =>
      have ht := congrFun h k.succ
      rw [jump_succ,jump_succ,ih] at ht
      exact sub_left_injective ht

def gapsMap (n : ℕ) : Points n ≃L[ℝ] Points n :=
  LinearEquiv.toContinuousLinearEquiv (LinearEquiv.ofBijective (delta n).toLinearMap
    ⟨delta_injective n,LinearMap.injective_iff_surjective.mp (delta_injective n)⟩)

structure Window (n : ℕ) where
  region : Set (Points n)
  isOpen : IsOpen region
  inside : region ⊆ chamber n
  nonempty : region.Nonempty

def allTimes (n : ℕ) : Window n :=
  ⟨chamber n,chamber_open n,Subset.rfl,chamber_nonempty n⟩

def Window.patch (V : Window n) : Patch n where
  U := delta n '' V.region
  isOpen := (gapsMap n).isOpenMap _ V.isOpen
  inside := by
    rintro _ ⟨x,hx,rfl⟩
    exact V.inside hx
  nonempty := V.nonempty.image _

abbrev Windows (J : Type) := ∀ {n : ℕ}, (Fin n → J) → Window n

abbrev Sample {J : Type} (V : Windows J) :=
  Σ n : ℕ, Σ i : Fin n → J, {q : RationalPoints n // embed q ∈ (V i).region}

theorem sample_countable {J : Type} [Countable J] (V : Windows J) : Countable (Sample V) :=
  inferInstance

def configuration {Tag : Type} {r : Tag → ℕ} {V : Windows (Index r)} (s : Sample V) :
    Config r := pack (basis ∘ s.2.1) (embed s.2.2.val)

theorem upper {Tag : Type} {r : Tag → ℕ} {V : Windows (Index r)} (s : Sample V) :
    Upper (configuration s) := strict_upper _ ((V s.2.1).inside s.2.2.property)

end EuclideanStates

open EuclideanStates Wightman
variable {n : ℕ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {L : Type} [AddCommGroup L] [Module ℂ L] {d : Last.Data E} {W : Wightman.System d L}

namespace Wightman.System

lemma annihilate_rational (hw : W.Fixed) (i : Fin n → L) (V : Window n) (v : E)
    (hz : ∀ q : RationalPoints n, embed q ∈ V.region →
      ⟪v,W.point i (delta n (embed q))⟫_ℂ = 0) :
    Cone.scalar (W.distribution i) v = 0 := by
  apply Cone.patch_unique (B := V.patch) (W.spectral hw i v)
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨s,ht⟩ := sample_sequence x
  have hl := ((W.analytic i v _ (V.inside hx)).continuousAt.tendsto.comp
    ((delta n).continuous.continuousAt.tendsto.comp ht))
  apply tendsto_nhds_unique hl
  apply tendsto_const_nhds.congr'
  filter_upwards [ht.eventually (V.isOpen.eventually_mem hx)] with j hj
  exact (hz _ hj).symm

namespace Generators
variable (G : W.Generators) (V : Windows G.J)

def rational (s : Sample V) :=
  W.point (G.label ∘ s.2.1) (delta s.1 (embed s.2.2.val))

theorem rational_total : Last.Total (G.rational V) := by
  apply Reeh.total_of_inner
  intro v hv
  have hz (i : Labels G.J) : Cone.scalar (W.distribution (G.label ∘ i.2)) v = 0 := by
    exact annihilate_rational G.fixed _ (V i.2) v
      (fun q hq => hv ⟨i.1,i.2,q,hq⟩)
  have he : innerSL ℂ v = 0 := by
    apply ContinuousLinearMap.ext_on G.cyclic
    rintro _ ⟨⟨i,φ⟩,rfl⟩
    exact congrArg (fun D : RawTest i.1 →L[ℂ] ℂ => D φ) (hz i)
  exact (inner_self_eq_zero (𝕜 := ℂ)).mp
    (congrArg (fun D : E →L[ℂ] ℂ => D v) he)

end Generators
end Wightman.System

namespace Wightman.Multiplet
variable {Tag : Type} {r : Tag → ℕ} (M : Multiplet W r)
    (hs : Submodule.span ℂ (range M.C) = ⊤) (V : Windows (Index r))

include hs in
theorem rational_total : Last.Total (fun s : Sample V => M.os (configuration s)) := by
  have he : (fun s : Sample V => M.os (configuration s)) = (M.generators hs).rational V := by
    funext s
    exact M.os_pack (M.generators hs).fixed _ ((V s.2.1).inside s.2.2.property)
  rw [he]
  exact (M.generators hs).rational_total V

include hs in
theorem os_total : Last.Total (fun F : {F : Config r // Upper F} => M.os F.val) := by
  let A : Windows (Index r) := fun {n} _ => allTimes n
  apply (M.rational_total hs A).mono
  apply Submodule.span_mono
  rintro _ ⟨s,rfl⟩
  exact ⟨⟨_,upper s⟩,rfl⟩

end Wightman.Multiplet
end TensorWightman.QFT
