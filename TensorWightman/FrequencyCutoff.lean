module

public import TensorWightman.ConnectedSpectrum

@[expose] public section

/-!
# Evaluating a translation spectral test by one joint test

The weak limit may be indexed by an arbitrary filter. The key step
is a Schwartz test independent of the hierarchy. It implements a
frequency cutoff on the right block of an ordered correlation.
-/

noncomputable section
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.ComponentData
open Profile Tube Reconstruction JointVacuum Wightman
open Fields (Index)
open Last.Bochner (SpectralZero scale)

variable {Tag : Type} {r : Tag → ℕ} (D : Kernels r)

def packetEval (a : TestPacket r) := D a.labels a.test

lemma elementary_eval (l : ComponentList r) : packetEval D (elementaryPacket l) = read D l := rfl

lemma in_position (l : ComponentList r) : (packet l).position = elementaryPacket l := by
  simp only [packet,Packet.position,elementaryPacket,comp_def]
  erw [position_elementary (fun j => (l.get j).2)]

lemma mixed_read (l m : ComponentList r) :
    mixed D (packet l).position (packet m).position = read D (adjointList l ++ m) := by
  rw [in_position,in_position,mixed_ordered,elementary_star,← elementary_eval,elementary_append]
  rfl

def cutoff (l m : ComponentList r) (f : Last.Bochner.Test) : TestPacket r :=
  let a := packet l
  let b := packet m
  let C := Lists.Cut.atLength a.size b.size
  ⟨a.size + b.size,C.join a.labels b.labels,toPosition _
    (filtered (rightFrequency C) (System.glued C a.test b.test) f)⟩

theorem cutoff_eval (l m : ComponentList r) (f : Last.Bochner.Test) :
    packetEval D (cutoff l m f) =
      ∫ x, Last.Bochner.transform f x * coefficient D l m (scale x) := by
  let a := packet l
  let b := packet m
  let C := Lists.Cut.atLength a.size b.size
  let T := (D (C.join a.labels b.labels)).comp (toPosition _).toContinuousLinearMap
  change T (filtered (rightFrequency C) (System.glued C a.test b.test) f) = _
  rw [filter_identity]
  apply integral_congr_ae
  filter_upwards with x
  rw [coefficient,← mixed_read,packet_shift,← glued_move]
  change Last.Bochner.transform f x * D _ (toPosition _ (System.glued _ _ _)) = _
  rw [glued_position]
  rfl

def connected (l : ComponentList r) (x : H4) :=
  coefficient D l l x - conj (read D l) * read D l

lemma frequency_zero (f : Last.Bochner.Test) : (∫ x, Last.Bochner.transform f x) = f 0 := by
  conv_rhs => rw [Last.Bochner.inverse]
  simp [mode]


lemma uncentered_pair (X : Data r) (h : Cluster.Basic X.distributions.words (TensorLabels.labels r))
    (l : ComponentList r) :
    coefficient X.D l l = Cluster.pair (X.distributions.words.space.vectors.motion h.covariant)
      (X.distributions.words.space.vectors.ket (liftList l))
      (X.distributions.words.space.vectors.ket (liftList l)) := by
  rw [h.system.coefficient,Testing.coefficient_eq]

theorem cutoff_connected (X : Data r) (h : Cluster.Basic X.distributions.words (TensorLabels.labels r))
    (l : ComponentList r) (f : Last.Bochner.Test) :
    (∫ x, Last.Bochner.transform f x * connected X.D l (scale x)) =
      packetEval X.D (cutoff l l f) - f 0 * (conj (read X.D l) * read X.D l) := by
  have hi : Integrable (fun x => Last.Bochner.transform f x * coefficient X.D l l (scale x)) := by
    rw [uncentered_pair X h]
    exact (h.system.regular _).integrable f
  simp only [connected,mul_sub]
  rw [integral_sub hi ((Last.Bochner.transform f).integrable.mul_const _),
    ← cutoff_eval,integral_mul_const,frequency_zero]

end TensorWightman.QFT.ComponentData
