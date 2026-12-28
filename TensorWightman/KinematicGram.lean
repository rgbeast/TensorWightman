module

public import TensorWightman.ReflectedGerm
public import TensorWightman.ReflectionEntry

@[expose] public section

/-!
# Truncated determination before clustering

For a fixed arity, one cut suffices. For all arities up to a given
order, any selection of cuts covering those orders suffices. In
particular the left and right degree bounds may be different.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT
open Profile Tube Multi JointVacuum EuclideanStates
open Lists (Cut)

namespace ComponentData
open JointVacuum Reconstruction
open TensorLabels (labels component)
open Fields (Index)

theorem Kinematics.invariant {Tag : Type} {r : Tag → ℕ} {D : Kernels r}
    (h : Kinematics D) {n : ℕ} (i : Fin n → Index r) : ShiftInvariant (D i) := by
  intro a F
  have hc := (h.data.covariant_iff.mp h.covariance).2 (Frame.move a) (component ∘ i) F
  have ht : (labels r).onLabel (Frame.move a) ∘ (component ∘ i) = component ∘ i :=
    funext fun j => (labels r).onLabel_move a (component (i j))
  rw [ht,h.data.recovers,act_translate] at hc
  exact hc


variable {Tag : Type} {r : Tag → ℕ} {D B : Kernels r} {V : Windows (Index r)}
    {n m d a b : ℕ}

/-- Equality of the entries of a specified pair of degrees fixes all
joint distributions at their sum. -/
theorem Kinematics.determine_cut (h : Kinematics D) (k : Kinematics B)
    (V : Windows (Index r)) (n m : ℕ)
    (he : ∀ s t : Sample V, s.1 = n → t.1 = m → reflectionEntry D s t = reflectionEntry B s t)
    (p : Fin (n+m) → Index r) : D p = B p := by
  let C := Cut.atLength n m
  obtain ⟨i,j,rfl⟩ := C.join_onto p
  apply reflected_injective C (V i) (V j) (h.invariant _) (k.invariant _)
    (tails_of_conserved (h.spectrum _)) (tails_of_conserved (k.spectrum _))
  intro q hq u hu
  have e := he ⟨n,i,q,hq⟩ ⟨m,j,u,hu⟩ rfl rfl
  rw [reflectionEntry_eq,reflectionEntry_eq] at e
  exact mul_left_cancel₀ (reflectionPhase_ne i j) e

/-- The relation lists the pairs of degrees to be compared. -/
def CoversOrders (R : ℕ → ℕ → Prop) (d : ℕ) : Prop :=
  ∀ l ≤ d, ∃ n m, n + m = l ∧ R n m

def Rectangle (a b n m : ℕ) : Prop := n ≤ a ∧ m ≤ b

lemma rectangle_covers (a b : ℕ) : CoversOrders (Rectangle a b) (a+b) := by
  intro l hl
  exact ⟨min a l,l - a,by omega,by unfold Rectangle; omega⟩

/-- At most one pair for each total degree. -/
def Balanced (d n m : ℕ) : Prop := n + m ≤ d ∧ n ≤ m ∧ m ≤ n + 1

lemma balanced_covers (d : ℕ) : CoversOrders (Balanced d) d := by
  intro l hl
  exact ⟨l / 2,(l+1) / 2,by omega,by unfold Balanced; omega⟩

def SameEntries (D B : Kernels r) (V : Windows (Index r)) (R : ℕ → ℕ → Prop) : Prop :=
  ∀ s t : Sample V, R s.1 t.1 → reflectionEntry D s t = reflectionEntry B s t

theorem Kinematics.determine_entries (h : Kinematics D) (k : Kinematics B)
    {R : ℕ → ℕ → Prop} (hc : CoversOrders R d) (he : SameEntries D B V R) :
    SameThrough D B d := by
  intro l hl
  obtain ⟨n,m,rfl,hr⟩ := hc l hl
  exact h.determine_cut k V n m (fun s t hs ht => he s t (by rwa [hs,ht]))

theorem SameThrough.entries (h : SameThrough D B d) (V : Windows (Index r))
    {R : ℕ → ℕ → Prop} (hr : ∀ n m, R n m → n + m ≤ d) : SameEntries D B V R := by
  intro s t hst
  rw [reflectionEntry_eq,reflectionEntry_eq]
  exact congrArg (reflectionPhase s.2.1 t.2.1 * ·)
    (DFunLike.congr_fun (h (hr _ _ hst) ((Cut.atLength _ _).join s.2.1 t.2.1)) _)

theorem Kinematics.rectangle_iff (h : Kinematics D) (k : Kinematics B)
    (V : Windows (Index r)) (a b : ℕ) :
    SameEntries D B V (Rectangle a b) ↔ SameThrough D B (a+b) :=
  ⟨h.determine_entries k (rectangle_covers a b),fun e =>
    e.entries V fun _ _ hr => Nat.add_le_add hr.1 hr.2⟩

theorem Kinematics.balanced_iff (h : Kinematics D) (k : Kinematics B)
    (V : Windows (Index r)) (d : ℕ) :
    SameEntries D B V (Balanced d) ↔ SameThrough D B d :=
  ⟨h.determine_entries k (balanced_covers d),fun e => e.entries V fun _ _ hr => hr.1⟩

theorem Kinematics.gram_through_iff (h : Kinematics D) (k : Kinematics B)
    (V : Windows (Index r)) (d : ℕ) :
    (∀ s t : Sample V, s.1 ≤ d → t.1 ≤ d → reflectionEntry D s t = reflectionEntry B s t) ↔
      SameThrough D B (2*d) := by
  rw [two_mul,← h.rectangle_iff k V d d]
  exact ⟨fun e s t hr => e s t hr.1 hr.2,fun e s t hs ht => e s t ⟨hs,ht⟩⟩

/-- An independent proof of the finite reflection theorem for realized fields. -/
theorem WightmanAxioms.gram_through_analytic (h : WightmanAxioms D) (k : WightmanAxioms B)
    (V : Windows (Index r)) (d : ℕ) :
    h.GramThrough k V d ↔ SameThrough D B (2*d) := by
  rw [← h.kinematics.gram_through_iff k.kinematics V d]
  simp only [GramThrough,h.reflectionEntry_eq,k.reflectionEntry_eq]

end ComponentData
end TensorWightman.QFT
