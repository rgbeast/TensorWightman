module

public import TensorWightman.FixedShape
public import TensorWightman.FixedTails

/-!
# Weak convergence tested by translations of a single profile

The local observations may refer to genuine growing truncations. No
stage is assumed to have the full axioms or a positive mass gap.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open TensorWightman TensorWightman.QFT TensorWightman.QFT.ComponentData
open Profile Tube Multi JointVacuum EuclideanStates
open _root_.TensorWightman.QFT.Fields (Index)
open Corr (SpaceTest)
open Reeh (response)

namespace TensorWightman.QFT.ShapeLimits
open FixedShape
variable {I Tag : Type} {r : Tag → ℕ} {A : I → Kernels r} {L : Filter I}
    {X D : Set H4} {f : SpaceTest} {V : Windows (Index r)}

def Observations (A : I → Kernels r) (L : Filter I) (f : SpaceTest) (X D : Set H4) : Prop :=
  ∀ {m : ℕ} (i : Fin m → Index r), ∀ F ∈ products m f X D,
    ∃ z, Tendsto (fun k => A k i F) L (𝓝 z)

theorem unique {B C : Kernels r} (hk : Kinematics B) (hc : Kinematics C)
    (hd : Dense D) (hu : IsOpen X) (hn : X.Nonempty) (hf : ∀ p, response p f ≠ 0)
    (he : Observations A L f X D) {u v : Ultrafilter I} (hu' : ↑u ≤ L) (hv : ↑v ≤ L)
    (hb : WeakLimit A u B) (hw : WeakLimit A v C) : @B = @C := by
  apply (FixedShape.complete hk hc hu hn hd hf).mp
  intro m i F hF
  obtain ⟨z,hz⟩ := he i F hF
  exact (tendsto_nhds_unique (hb i F) (hz.mono_left hu')).trans
    (tendsto_nhds_unique (hz.mono_left hv) (hw i F))

theorem kinematic [L.NeBot] (hg : Growing A L) (hb : ∀ d, DiagonalTail A L d)
    (hd : Dense D) (hu : IsOpen X) (hn : X.Nonempty) (hf : ∀ p, response p f ≠ 0) :
    Observations A L f X D ↔ ∃! B : Kernels r, Kinematics B ∧ WeakLimit A L B := by
  constructor
  · intro he
    obtain ⟨u,hul⟩ := Ultrafilter.exists_le L
    obtain ⟨B,⟨hk,hb'⟩,_⟩ := FixedTails.ultra_of_le hul hg hb
    have hw : WeakLimit A L B := by
      intro m i F
      apply (tendsto_iff_ultrafilter _ _ _).mpr
      intro v hv
      obtain ⟨C,⟨hc,hw⟩,_⟩ := FixedTails.ultra_of_le hv hg hb
      have hh : @C = @B := unique hc hk hd hu hn hf he hv hul hw hb'
      subst C
      exact hw i F
    exact ⟨B,⟨hk,hw⟩,fun _ k => WeakLimit.unique k.2 hw⟩
  · rintro ⟨B,⟨_,w⟩,_⟩ _ i F _
    exact ⟨_,w i F⟩

theorem reconstruction [L.NeBot] (hg : Growing A L) (hb : ∀ d, DiagonalTail A L d)
    (hd : Dense D) (hu : IsOpen X) (hn : X.Nonempty) (hf : ∀ p, response p f ≠ 0) :
    (Observations A L f X D ∧ FrequentCluster A L V) ↔
      ∃! B : Kernels r, WightmanAxioms B ∧ WeakLimit A L B := by
  constructor
  · rintro ⟨he,hc⟩
    obtain ⟨B,⟨hk,w⟩,_⟩ := (kinematic hg hb hd hu hn hf).mp he
    have h := (window_cluster_iff V).mpr ⟨hk,(w.cluster_iff V).mp hc⟩
    exact ⟨B,⟨h,w⟩,fun _ k => WeakLimit.unique k.2 w⟩
  · rintro ⟨B,⟨h,w⟩,_⟩
    exact ⟨fun _ _ _ => ⟨_,w _ _⟩,(w.cluster_iff V).mpr ((window_cluster_iff V).mp h).2⟩

end TensorWightman.QFT.ShapeLimits
