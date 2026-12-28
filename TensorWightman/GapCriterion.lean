module

public import TensorWightman.FrequencyCutoff

@[expose] public section

/-!
# A gapped Wightman criterion without a cluster limit

After normalization, positivity, covariance, locality and spectrum,
a fixed low-energy equality can replace both the infinite-distance
cluster test and the desired lower bound on the physical energy.
It is enough to check the equality on the selected diagonal lists.
-/

noncomputable section
open MeasureTheory Set Function Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.ComponentData
open Profile Tube Reconstruction JointVacuum
open Fields (Index)
open TensorLabels (Space labels component)
open Last.Bochner (Test SpectralZero)
open Testing (ListsOfBumps unpack)

variable {Tag : Type} {r : Tag → ℕ} {D : Kernels r} {b : ℝ}
    {M : Model (Space r)}

/-- All distribution axioms except vacuum clustering. -/
structure Kinematics (D : Kernels r) : Prop where
  normalized : ∀ i : Fin 0 → Index r, D i (product 0) = 1
  positivity : MatrixPositive (fun a b => ordered D (packetStar a) b)
  covariance : ∀ {n : ℕ} (g : Frame) (i : Fin n → Index r) (F : JointTest n),
    (∑ b : Indices i, (∏ k, TensorLabels.coefficient (i k) (b k) g.lin) *
      D (reindex i b) (act n g F)) = D i F
  locality : ∀ {n : ℕ} (i : Fin (n+2) → Index r) (k : Fin (n+1)) (F : JointTest (n+2)),
    HasCompactSupport ⇑F → tsupport F ⊆ spacelike k →
      D i F = D (i ∘ adjacent k) (permute (adjacent k) F)
  spectrum : ∀ {n : ℕ} (i : Fin n → Index r), Carriers.OnCompact (conservedCone n)
    ((D i).comp (toPosition n).toContinuousLinearMap)

def Kinematics.data (h : Kinematics D) : Data r :=
  ⟨D,h.normalized,(matrix_mixed D).mp h.positivity⟩

theorem WightmanAxioms.kinematics (h : WightmanAxioms D) : Kinematics D :=
  ⟨h.normalized,h.positivity,h.covariance,h.locality,h.spectrum⟩

theorem Kinematics.basic (h : Kinematics D) :
    Cluster.Basic h.data.distributions.words (labels r) := by
  let X := h.data
  have hs : X.distributions.Spectrum :=
    fun i F hf hz => X.spectrum_iff.mp h.spectrum i F hf (fun p hp => hz p hp.2)
  exact ⟨X.distributions.covariant_words (X.covariant_iff.mp h.covariance),
    X.distributions.local_iff.mp (X.distributions.local_compact_iff.mp (X.local_iff.mp h.locality)),
    fun l => X.distributions.forward_words hs l l⟩

def isolated (D : Kernels r) (b : ℝ) (l : ComponentList r) : Prop :=
  ∀ f : Test, HasCompactSupport ⇑f → tsupport f ⊆ Last.below b →
    packetEval D (cutoff l l f) = f 0 * (conj (read D l) * read D l)

def Isolation (D : Kernels r) (b : ℝ) : Prop :=
  ∀ p : ListsOfBumps r, isolated D b (unpack p)

theorem Kinematics.isolated_iff (h : Kinematics D) (l : ComponentList r) :
    isolated D b l ↔ SpectralZero (connected D l) (Last.below b) := by
  unfold isolated SpectralZero
  refine forall_congr' fun f => imp_congr_right fun _ => imp_congr_right fun _ => ?_
  exact sub_eq_zero.symm.trans
    (iff_of_eq (congrArg (fun z : ℂ => z = 0) (cutoff_connected h.data h.basic l f).symm))

theorem Kinematics.wightman (h : Kinematics D) (hb : 0 < b) (hz : Isolation D b) :
    WightmanAxioms D := by
  apply (wightman_iff h.data).mpr
  apply Testing.axioms_of_diagonal h.data h.covariance h.locality h.spectrum
  intro p
  apply (Testing.diagonal_iff h.data p).mpr
  apply h.basic.system.diagonal_limit hb
  rw [Testing.coefficient_eq,Testing.read_eq]
  exact (h.isolated_iff _).mp (hz p)

lemma Represents.connected_pair (m : Represents D M) (l : ComponentList r) :
    connected D l = Cluster.pair M.data.M (M.data.o.Q (M.ket (liftList l)))
      (M.data.o.Q (M.ket (liftList l))) := by
  let h := m.realizes m.axioms
  have hw : read D l = ⟪M.data.o.Ω,M.ket (liftList l)⟫_ℂ := by
    rw [← read_lift m.axioms,← h.word_values]
    rfl
  funext x
  rw [Last.connected_pair _ _ M.data.vacuumInvariant,connected,hw,← coefficient_lift m.axioms,
    h.word_coefficient]
  rfl

theorem Represents.isolated (m : Represents D M)
    (he : M.data.J.projection (Last.energyBand b) = 0) (l : ComponentList r) :
    ComponentData.isolated D b l := by
  rw [m.axioms.kinematics.isolated_iff,m.connected_pair]
  exact M.data.connected_below he _

theorem Represents.isolation_iff (m : Represents D M) :
    Isolation D b ↔ M.data.J.projection (Last.energyBand b) = 0 := by
  refine ⟨fun h => ?_,fun he p => m.isolated he (unpack p)⟩
  apply ((m.realizes m.axioms).sampled_projection_iff (Last.energy_open b)
    (TensorLabels.span r) (Cluster.samples_determine 0)).mpr
  intro l hl
  obtain ⟨p,rfl⟩ := Testing.list_of_sample hl
  rw [coefficient_lift m.axioms]
  intro f hc hs
  have hz : f 0 = 0 := by
    by_contra hn
    have hx := (hs (subset_tsupport f hn)).1
    exact lt_irrefl (0 : ℝ) hx
  rw [← cutoff_eval,h p f hc (fun z ha => (hs ha).2),hz,zero_mul]

theorem gapped_iff (hb : 0 < b) :
    Kinematics D ∧ Isolation D b ↔
      ∃ M : Model (Space r), Represents D M ∧ M.data.J.projection (Last.massBand b) = 0 := by
  constructor
  · rintro ⟨h,hz⟩
    have w := h.wightman hb hz
    exact ⟨w.reconstruct,w.represents,
      (w.reconstruct.data.mass_gap_iff hb).mpr (w.represents.isolation_iff.mp hz)⟩
  rintro ⟨M,m,hg⟩
  exact ⟨m.axioms.kinematics,m.isolation_iff.mpr ((M.data.mass_gap_iff hb).mp hg)⟩

end TensorWightman.QFT.ComponentData
