module

public import TensorWightman.CountablePositive
public import TensorWightman.CountableCluster
public import TensorWightman.PacketSystem

@[expose] public section

/-!
# Countably many scalar checks for Wightman admissibility

Fix the species and tensor ranks. One family of probes works for every
candidate tempered distribution hierarchy. For countably many species
the family is countable. Its only limit tests are along integer translates
of the same spacelike vector. The dense sequences use classical choice.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.ComponentData
open Profile Tube Reconstruction JointVacuum
open Fields (Index)

variable {Tag : Type} {r : Tag → ℕ} (D : Kernels r)

namespace Testing

abbrev FrameCodes (r : Tag → ℕ) := Σ n : ℕ, (Fin n → Index r) × ℕ × ℕ
abbrev LocalCodes (r : Tag → ℕ) := Σ n : ℕ, (Fin (n+2) → Index r) × Fin (n+1) × ℕ

abbrev Query (r : Tag → ℕ) :=
  Unit ⊕ Probe (Codes r) ⊕ FrameCodes r ⊕ LocalCodes r ⊕ Codes r ⊕ ListsOfBumps r

theorem countable_queries (r : Tag → ℕ) [Countable Tag] : Countable (Query r) := by
  let : Countable (Cluster.samples 0) := Cluster.samples_countable 0
  infer_instance

open Sum

def check : Query r → Prop
  | inl _ => D Fin.elim0 (product 0) = 1
  | inr (inl a) => positive D a
  | inr (inr (inl ⟨_,i,a,b⟩)) => covariant D i a b
  | inr (inr (inr (inl ⟨_,i,k,a⟩))) => localSwap D i k a
  | inr (inr (inr (inr (inl ⟨_,i,a⟩)))) => support D i a
  | inr (inr (inr (inr (inr p)))) => diagonal D p

theorem admissible_iff : WightmanAxioms D ↔ ∀ q, check D q := by
  constructor
  · intro h q
    rcases q with _|a|⟨n,i,a,b⟩|⟨n,i,k,a⟩|⟨n,i,a⟩|p
    · exact h.normalized _
    · exact (positive_iff D).mpr h.data.positive a
    · exact (covariant_iff h.data).mpr h.axioms.covariant i a b
    · exact (local_iff h.data).mpr h.axioms.locality i k a
    · exact (support_iff h.data).mpr h.axioms.spectrum i a
    · exact diagonal_of_axioms h.data h.axioms p
  intro h
  have hn (i : Fin 0 → Index r) : D i (product 0) = 1 := by
    rw [show i = Fin.elim0 from funext fun j => Fin.elim0 j]
    exact h (inl ())
  let X : Data r := ⟨D,hn,(positive_iff D).mp (fun a => h (inr (inl a)))⟩
  apply (wightman_iff X).mpr
  refine axioms_of_diagonal X ((covariant_iff X).mp ?_) ((local_iff X).mp ?_)
    ((support_iff X).mp ?_) ?_
  · exact fun i a b => h (inr (inr (inl ⟨_,i,a,b⟩)))
  · exact fun i k a => h (inr (inr (inr (inl ⟨_,i,k,a⟩))))
  · exact fun i a => h (inr (inr (inr (inr (inl ⟨_,i,a⟩)))))
  · exact fun p => h (inr (inr (inr (inr (inr p)))))

theorem operator_iff :
    (∀ q, check D q) ↔ ∃ X : OperatorTheory.System r, X.Matches D :=
  (admissible_iff D).symm.trans (OperatorTheory.realization_iff D)

theorem packet_iff :
    (∀ q, check D q) ↔ ∃ X : OperatorTheory.System r, X.Matches D ∧ X.domain = X.borchers ∧
      ∀ (a : TestPacket r) (x : X.domain), X.joint x a.labels a.test ∈ X.domain := by
  constructor
  · intro hc
    obtain ⟨X,hX,_,he,hs,_⟩ := OperatorTheory.packet_reconstruction ((admissible_iff D).mpr hc)
    exact ⟨X,hX,he,hs⟩
  · rintro ⟨X,hX,_⟩
    exact (operator_iff D).mpr ⟨X,hX⟩

end Testing
end TensorWightman.QFT.ComponentData
