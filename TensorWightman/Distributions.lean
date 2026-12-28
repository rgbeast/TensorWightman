module

public import TensorWightman.Symmetries

@[expose] public section

/-!
# Joint Wightman distributions

All input data here concern independent label tuples and scalar
tempered distributions in spacetime. Vacuum positivity is tested on
finite sums of packets, including mixed arities. Covariance, locality
and the spectrum condition are stated on full joint tests.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.JointVacuum
open Profile Tube Wightman Reconstruction
open Corr (SpaceTest)
open Lists (Cut)

variable {L : Type} {n m d : ℕ}

def adjacent (k : Fin (n+1)) : Equiv.Perm (Fin (n+2)) :=
  Equiv.swap k.castSucc k.succ

def spacelike (k : Fin (n+1)) : Set (Positions (n+2)) :=
  {x | Last.square (x k.castSucc - x k.succ) < 0}

structure PositionPacket (L : Type) where
  size : ℕ
  labels : Fin size → L
  test : JointTest size

def Packet.position (a : Packet L) : PositionPacket L :=
  ⟨a.size,a.labels,toPosition a.size a.test⟩

def PositionPacket.momentum (a : PositionPacket L) : Packet L :=
  ⟨a.size,a.labels,toMomentum a.size a.test⟩

def PositionPacket.move (a : PositionPacket L) (x : H4) : PositionPacket L :=
  ⟨a.size,a.labels,translate a.size x a.test⟩

lemma Packet.position_momentum (a : Packet L) : a.position.momentum = a := by
  rw [Packet.position,PositionPacket.momentum]
  simp only [JointVacuum.momentum_position]

lemma PositionPacket.momentum_position (a : PositionPacket L) : a.momentum.position = a := by
  rw [PositionPacket.momentum,Packet.position]
  simp only [JointVacuum.position_momentum]

lemma PositionPacket.move_momentum (a : PositionPacket L) (x : H4) :
    (a.move x).momentum = a.momentum.move x := by
  rw [PositionPacket.move,PositionPacket.momentum,PositionPacket.momentum,Packet.move]
  simp only [translate_momentum]

variable [AddCommGroup L] [Module ℂ L]

def spatialPairing (D : ∀ {k : ℕ}, (Fin k → L) → JointTest k →L[ℂ] ℂ)
    (A : L →ₛₗ[starRingEnd ℂ] L) (a b : PositionPacket L) : ℂ :=
  let cut := Cut.atLength a.size b.size
  D (cut.join (A ∘ a.labels) b.labels) (cross cut a.test b.test)

/-- Kinematic input. The label type may include species and tensor indices. -/
structure Distributions (L : Type) [AddCommGroup L] [Module ℂ L] where
  D : ∀ {n : ℕ}, (Fin n → L) → JointTest n →L[ℂ] ℂ
  A : L →ₛₗ[starRingEnd ℂ] L
  involution : Involutive A
  linear : ∀ {n : ℕ} (i : Fin n → L) (k : Fin n),
    ∃ B : L →ₗ[ℂ] JointTest n →L[ℂ] ℂ, ∀ u, D (update i k u) = B u
  normalized : D (0 : Fin 0 → L) (product 0) = 1
  positive : KernelPositive (spatialPairing D A)

namespace Distributions
variable (S : Distributions L)

/-- Momentum reading with the test transform convention of `toMomentum`. -/
def momentum (i : Fin n → L) : RawTest n →L[ℂ] ℂ :=
  (S.D i).comp (toPosition n).toContinuousLinearMap

def value (a : PositionPacket L) : ℂ := S.D a.labels a.test

def coefficient (a b : PositionPacket L) (x : H4) :=
  spatialPairing S.D S.A a (b.move x)

def Covariant (R : Labels L) : Prop :=
  (∀ g u, R.onLabel g (S.A u) = S.A (R.onLabel g u)) ∧
  ∀ {n : ℕ} (g : Frame) (i : Fin n → L) (F : JointTest n),
    S.D (R.onLabel g ∘ i) (act n g F) = S.D i F

/-- Adjacent spacelike exchange for arbitrary joint Schwartz functions. -/
def Local : Prop :=
  ∀ {n : ℕ} (i : Fin (n+2) → L) (k : Fin (n+1)) (F : JointTest (n+2)),
    tsupport F ⊆ spacelike k →
    S.D i F = S.D (i ∘ adjacent k) (permute (adjacent k) F)

/-- Spectral support is tested against compactly supported smooth functions.
The common translation is handled by `Covariant`. -/
def Spectrum : Prop :=
  ∀ {n : ℕ} (i : Fin n → L), Carriers.OnCompact (forwardCone n) (S.momentum i)

/-- Factorization along one common sequence of translations. -/
def Clusters : Prop :=
  ∃ x : ℕ → H4, ∀ a b, Tendsto (fun j => S.coefficient a b (x j))
    atTop (𝓝 (conj (S.value a) * S.value b))

structure Axioms (R : Labels L) : Prop where
  covariant : S.Covariant R
  locality : S.Local
  spectrum : S.Spectrum
  cluster : S.Clusters

lemma momentum_labels : LabelLinear (fun {_} i => S.momentum i) := by
  intro n i k
  obtain ⟨B,hB⟩ := S.linear i k
  let T := (toPosition n).toContinuousLinearMap
  let C : L →ₗ[ℂ] RawTest n →L[ℂ] ℂ := {
    toFun := fun u => (B u).comp T
    map_add' := by intro u v; ext F; simp
    map_smul' := by intro c u; ext F; simp }
  refine ⟨C,fun u => ?_⟩
  change (S.D (update i k u)).comp T = (B u).comp T
  rw [hB]

lemma momentum_normalized : S.momentum (0 : Fin 0 → L) Lists.one = 1 := by
  have he : toPosition 0 Lists.one = product 0 := by
    rw [← empty_transform (0 : Fin 0 → SpaceTest),position_momentum]
  change S.D (0 : Fin 0 → L) (toPosition 0 Lists.one) = _
  rw [he,S.normalized]

lemma momentum_pairing (a b : Packet L) :
    pairing (fun {_} i => S.momentum i) S.A a b =
      spatialPairing S.D S.A a.position b.position := by
  let cut := Cut.atLength a.size b.size
  exact congrArg (S.D (cut.join (S.A ∘ a.labels) b.labels))
    (glued_position cut a.test b.test)

theorem momentum_positive :
    KernelPositive (pairing (fun {_} i => S.momentum i) S.A) := by
  let v := S.positive.realize.vectors
  have he : pairing (fun {_} i => S.momentum i) S.A =
      (fun a b => ⟪v.ket a.position,v.ket b.position⟫_ℂ) := by
    funext a b
    rw [v.gram,S.momentum_pairing]
  rw [he]
  exact Original.positive (v.ket ∘ Packet.position)

def family : Family L where
  K := S.momentum
  A := S.A
  involution := S.involution
  labels := S.momentum_labels
  normalized := S.momentum_normalized
  positive := S.momentum_positive

def words := S.family.words

lemma on_product (i : Fin n → L) (f : Fin n → SpaceTest) :
    S.words.W (wordAt i f) = S.D i (product f) := by
  rw [words,S.family.on_product]
  exact congrArg (S.D i) (position_elementary f)

lemma packet_value (l : Words L) : S.value (packet l).position = S.words.W l := rfl

lemma packet_coefficient (a b : PositionPacket L) :
    S.family.coefficient a.momentum b.momentum = S.coefficient a b := by
  funext x
  rw [Family.coefficient,← PositionPacket.move_momentum]
  exact (S.momentum_pairing a.momentum (b.move x).momentum).trans (by
    rw [PositionPacket.momentum_position,PositionPacket.momentum_position]
    rfl)

lemma word_coefficient (l r : Words L) :
    S.words.coefficient l r = S.coefficient (packet l).position (packet r).position := by
  rw [words,S.family.coefficient_words,← S.packet_coefficient,
    Packet.position_momentum,Packet.position_momentum]

lemma cluster_words (h : S.Clusters) :
    ∃ x : ℕ → H4, ∀ l r, Tendsto (fun j => S.words.coefficient l r (x j))
      atTop (𝓝 (conj (S.words.W l) * S.words.W r)) := by
  obtain ⟨x,hx⟩ := h
  refine ⟨x,fun l r => ?_⟩
  rw [S.word_coefficient]
  exact hx (packet l).position (packet r).position

lemma covariant_words {R : Labels L} (h : S.Covariant R) : S.words.Covariant R := by
  refine ⟨h.1,fun g l => ?_⟩
  have he {n : ℕ} (i : Fin n → L) (f : Fin n → SpaceTest) :
      S.words.W (R.act g (wordAt i f)) = S.words.W (wordAt i f) := by
    have ha : R.act g (wordAt i f) = wordAt (R.onLabel g ∘ i) (g.onTest ∘ f) := by
      simp only [Labels.act,wordAt,List.map_ofFn,comp_def]
    rw [ha,S.on_product,S.on_product,← act_product,h.2]
  simpa only [word_get] using! he (fun j => (l.get j).1) (fun j => (l.get j).2)

lemma forward_words (h : S.Spectrum) (l r : Words L) :
    Last.Bochner.SpectralZero (S.words.coefficient l r) Last.futureSetᶜ :=
  S.family.forward h l r

end Distributions
end TensorWightman.QFT.JointVacuum
