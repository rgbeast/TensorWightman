module

public import TensorWightman

@[expose] public section

/-!
# Common domains, locality and translations

Joint operators on the given domain have Hilbert-space values.
Reconstruction on the packet domain permits arbitrary iteration.
-/

set_option autoImplicit false
noncomputable section
open TensorWightman TensorWightman.QFT
open ComponentData JointVacuum OperatorTheory
open Fields (Index)
open Corr (SpaceTest)
open scoped Real

namespace PacketClient
variable {Tag : Type} {r : Tag → ℕ} {D : Kernels r}

example (h : WightmanAxioms D) :
    ∃ X : System r, X.Matches D ∧ X.domain = X.borchers ∧
      ∀ (a : TestPacket r) (x : X.domain), X.joint x a.labels a.test ∈ X.domain := by
  obtain ⟨X,hX,_,he,hs,_⟩ := packet_reconstruction h
  exact ⟨X,hX,he,hs⟩

variable (X : System r)

example (v : H4) :
    (X.S.data.generator v).HasCore X.borchers ∧
      (X.S.data.generator v).HasCore X.core :=
  ⟨X.packet_core v,X.polynomial_core v⟩

example (v : H4) (i : Index r) (f : SpaceTest) (x : X.borchers) :
    X.differentiated v (X.packetFields i f x) - X.packetFields i f (X.differentiated v x) =
      Complex.I • X.packetFields i (directional v f) x :=
  X.field_commutator v i f x

example {U V : Set H4} (hu : IsOpen U) (hv : IsOpen V)
    (hs : ∀ u ∈ U, ∀ v ∈ V, Last.square (u-v) < 0) {a b : TestPacket r}
    (ha : InRegion U a) (hb : InRegion V b) (x : X.borchers) :
    X.act a (X.act b x) = X.act b (X.act a x) :=
  X.spacelike_packets hu hv hs ha hb x

example {I : Type} [Fintype I] (h : X.Matches D) (p : I → TestPacket r) (c : I → ℂ)
    (hp : ∀ i, HasCompactSupport ⇑(p i).test) :
    (∀ x, X.jointSum p c x = 0) ↔ gramNormSq D p c = 0 :=
  System.Matches.identity_iff p c h hp

end PacketClient
