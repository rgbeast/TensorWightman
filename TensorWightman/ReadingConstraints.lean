module

public import TensorWightman.FiniteExistence
public import TensorWightman.FiniteEstimator
public import TensorWightman.AnalyticSystems

@[expose] public section

/-!
# Recognizing reflected data without a target hierarchy

The capped scalar trial systems make sense for arbitrary values on any
selection of rational window pairs. For one cut per order, a successful
family of trials determines a unique hierarchy, a unique holomorphic
continuation on the tubes, and a cyclic operator system up to unitary
equivalence. The witness data in a trial are just finitely many numbers.
-/

noncomputable section
open Function Filter Set Topology
open scoped Real Classical

namespace TensorWightman.QFT.ComponentData.FiniteTests
open Profile Tube Multi Reconstruction JointVacuum Constraints EuclideanStates
open Fields (Index)
open Lists (Cut)
open OperatorTheory (System)

variable {Tag : Type} {r : Tag → ℕ} {D E : Kernels r}
    {V : Windows (Index r)} {R : ℕ → ℕ → Prop} {g : Reading V R → ℂ}

/-- The test associated to a reflected observation includes both Wick phases. -/
def observation (s t : Sample V) : Term r :=
  .mul (.scalar (reflectionPhase s.2.1 t.2.1))
    (value ((Cut.atLength s.1 t.1).join s.2.1 t.2.1)
      (laplaceTest ((Cut.atLength s.1 t.1).fuse
        (delta s.1 (embed s.2.2.val)) (delta t.1 (embed t.2.2.val)))))

theorem eval_observation (D : Kernels r) (s t : Sample V) :
    (observation s t).eval (packetEval D) = reflectionEntry D s t :=
  (ComponentData.reflectionEntry_eq D s t).symm

/-- A separate closed error disk is permitted for each observation. -/
def Disks (g : Reading V R → ℂ) (η : Reading V R → ℝ) : Set (Test r) :=
  range fun p => Clause.disk (.diff (observation p.val.1 p.val.2) (.scalar (g p))) (η p)

theorem disks_iff (D : Kernels r) (g : Reading V R → ℂ) (η : Reading V R → ℝ) :
    Models (packetEval D) (Disks g η) ↔ ∀ p, dist (reading D p) (g p) ≤ η p := by
  rw [Disks,models_range]
  refine forall_congr' fun p => ?_
  rw [Clause.disk_iff,Expr.eval,eval_observation,dist_eq_norm]
  rfl

theorem observations_countable [Countable Tag] (g : Reading V R → ℂ) (η : Reading V R → ℝ) :
    (Disks g η).Countable := by
  let : Countable (Sample V) := sample_countable V
  exact countable_range _

abbrev Exact (g : Reading V R → ℂ) : Set (Test r) := Disks g 0

theorem exact_iff (D : Kernels r) (g : Reading V R → ℂ) :
    Models (packetEval D) (Exact g) ↔ reading D = g := by
  simp only [Exact,disks_iff,Pi.zero_apply,dist_le_zero,funext_iff]

theorem compatible_disks (g : Reading V R → ℂ) (η : Reading V R → ℝ) :
    Consistent (Disks g η) ↔ ∃ D : Kernels r, WightmanAxioms D ∧
      ∀ p, dist (reading D p) (g p) ≤ η p := by
  simp only [consistent_iff,disks_iff]

theorem origin_iff (g : Reading V R → ℂ) :
    Consistent (Exact g) ↔ ∃ D : Kernels r, WightmanAxioms D ∧ reading D = g := by
  simp only [consistent_iff,exact_iff]

theorem determine (hd : Kinematics D) (he : Kinematics E)
    (h : reading D = g) (k : reading E = g) {d : ℕ} (hc : CoversOrders R d) :
    SameThrough D E d := by
  apply hd.determine_entries (V := V) he hc
  exact fun s t hst => congrFun (h.trans k.symm) ⟨(s,t),hst⟩

theorem unique (hd : Kinematics D) (he : Kinematics E)
    (h : reading D = g) (k : reading E = g) (hc : ∀ d, CoversOrders R d) : @D = @E := by
  funext n i
  exact determine hd he h k (hc n) le_rfl i

theorem unique_origin (g : Reading V R → ℂ) (hc : ∀ d, CoversOrders R d) :
    Consistent (Exact g) ↔ ∃! D : Kernels r, WightmanAxioms D ∧ reading D = g := by
  rw [origin_iff]
  refine ⟨?_,ExistsUnique.exists⟩
  rintro ⟨D,h,k⟩
  exact ⟨D,⟨h,k⟩,fun _ e => unique e.1.kinematics h.kinematics e.2 k hc⟩

def Interpolates (F : AnalyticData.Family r) (g : Reading V R → ℂ) : Prop :=
  ∀ p, AnalyticData.entry F p.val.1 p.val.2 = g p

theorem interpolates_iff {F : AnalyticData.Family r} (h : AnalyticData.Represents F D)
    (hd : Kinematics D) : Interpolates F g ↔ reading D = g := by
  rw [funext_iff]
  exact forall_congr' fun p => iff_of_eq (congrArg (· = g p)
    (AnalyticData.Represents.entry_eq h (fun i => hd.invariant i) p.val.1 p.val.2))

theorem analytic_origin (g : Reading V R → ℂ) :
    Consistent (Exact g) ↔
      ∃ F : AnalyticData.Family r, AnalyticData.Axioms F V ∧ Interpolates F g := by
  rw [origin_iff]
  constructor
  · rintro ⟨D,hd,hg⟩
    exact ⟨_,AnalyticData.of_wightman hd V,(interpolates_iff
      (AnalyticData.canonical_represents hd.spectrum) hd.kinematics).mpr hg⟩
  rintro ⟨F,hf,hg⟩
  obtain ⟨D,⟨h,hd⟩,_⟩ := (AnalyticData.axioms_iff F V).mp hf
  exact ⟨D,hd,(interpolates_iff h hd.kinematics).mp hg⟩

/-- Uniqueness against *all* holomorphic interpolants on the difference tubes. -/
theorem continuation (h : Consistent (Exact g)) (hc : ∀ d, CoversOrders R d) :
    ∃ F : AnalyticData.Family r, AnalyticData.Axioms F V ∧ Interpolates F g ∧
      ∀ H : AnalyticData.Family r, (∀ d, AnalyticData.HolomorphicThrough H d) →
        Interpolates H g → ∀ d, AnalyticData.AgreeThrough F H d := by
  obtain ⟨F,hf,hg⟩ := (analytic_origin _).mp h
  refine ⟨F,hf,hg,?_⟩
  intro H hh he d
  have eq : AnalyticData.EqualSamples F H V R := fun s t hst =>
    (hg ⟨(s,t),hst⟩).trans (he ⟨(s,t),hst⟩).symm
  intro n hn i
  exact eq.determine (AnalyticData.Represents.holomorphic
    (AnalyticData.Regular.represents hf.controlled) d) (hh d) (hc d) hn i

theorem reconstruction (h : Consistent (Exact g)) (hc : ∀ d, CoversOrders R d) :
    ∃ X : System r, reading X.kernels = g ∧ X.domain = X.borchers ∧
      (∀ (a : TestPacket r) (x : X.domain), X.joint x a.labels a.test ∈ X.domain) ∧
      ∀ Y : System r, reading Y.kernels = g →
        ∃! U : X.E ≃ₗᵢ[ℂ] Y.E, X.Intertwines Y U := by
  obtain ⟨D,hd,hg⟩ := (origin_iff _).mp h
  obtain ⟨X,_,he,hb,hp,_⟩ := OperatorTheory.packet_reconstruction hd
  have hx : reading X.kernels = g := by rw [he]; exact hg
  exact ⟨X,hx,hb,hp,fun Y hy =>
    OperatorTheory.System.equivalent.mp (unique X.axioms.kinematics Y.axioms.kinematics hx hy hc)⟩

theorem balanced_origin [Countable Tag] (g : Reading V Staircase → ℂ) :
    RationalChecks (Exact g) ↔ ∃! D : Kernels r, WightmanAxioms D ∧ reading D = g :=
  (rational_checks_iff (observations_countable g 0)).trans (unique_origin g staircase_covers)

end TensorWightman.QFT.ComponentData.FiniteTests
