module

public import TensorWightman.AnalyticSamples
public import TensorWightman.WickVitali

@[expose] public section

/-!
# Finite determination on the tubes themselves

The samples are raw interior values with the fixed tensor Wick
factors. They have a meaning even without boundary growth, positivity,
translation covariance or a spectral representation.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real

namespace TensorWightman.QFT.AnalyticData
open Profile Tube JointVacuum EuclideanStates
open Fields (Index)
open Lists (Cut)
open ComponentData (Kernels Balanced CoversOrders SameThrough balanced_covers samplePoint
  sample_mem reflectionPhase reflectionPhase_ne)
open Forward (ComplexPoints afterFirst domain)

variable {Tag : Type} {r : Tag → ℕ} {F G : Family r} {D B : Kernels r}
    {V : Windows (Index r)} {d n m : ℕ} {R : ℕ → ℕ → Prop}

def HolomorphicThrough (F : Family r) (d : ℕ) : Prop :=
  ∀ {n : ℕ}, n ≤ d → ∀ i : Fin n → Index r, DifferentiableOn ℂ (F i) (domain (afterFirst n))

def AgreeThrough (F G : Family r) (d : ℕ) : Prop :=
  ∀ {n : ℕ}, n ≤ d → ∀ i : Fin n → Index r, EqOn (F i) (G i) (domain (afterFirst n))

def EqualSamples (F G : Family r) (V : Windows (Index r)) (R : ℕ → ℕ → Prop) : Prop :=
  ∀ s t : Sample V, R s.1 t.1 → entry F s t = entry G s t

theorem EqualSamples.determine (he : EqualSamples F G V R)
    (h : HolomorphicThrough F d) (k : HolomorphicThrough G d) (hc : CoversOrders R d) :
    AgreeThrough F G d := by
  intro l hl p
  obtain ⟨n,m,rfl,hr⟩ := hc l hl
  let C := Cut.atLength n m
  obtain ⟨i,j,rfl⟩ := C.join_onto p
  apply Forward.windows_unique C (V i) (V j) (h hl _) (k hl _)
  intro q hq u hu
  exact mul_left_cancel₀ (reflectionPhase_ne i j) (he ⟨n,i,q,hq⟩ ⟨m,j,u,hu⟩ hr)

theorem AgreeThrough.samples (he : AgreeThrough F G d) (V : Windows (Index r))
    (hr : ∀ n m, R n m → n + m ≤ d) : EqualSamples F G V R := by
  intro s t h
  exact congrArg (reflectionPhase s.2.1 t.2.1 * ·)
    (he (hr _ _ h) ((Cut.atLength _ _).join s.2.1 t.2.1) (sample_mem s t))

theorem balanced_iff (h : HolomorphicThrough F d) (k : HolomorphicThrough G d)
    (V : Windows (Index r)) :
    EqualSamples F G V (Balanced d) ↔ AgreeThrough F G d :=
  ⟨fun he => he.determine h k (balanced_covers d),fun he => he.samples V (fun _ _ hr => hr.1)⟩

theorem Represents.holomorphic (h : Represents F D) (d : ℕ) : HolomorphicThrough F d :=
  fun _ i => (h i).extension.holomorphic

theorem Represents.agree_iff (h : Represents F D) (k : Represents G B) (d : ℕ) :
    AgreeThrough F G d ↔ SameThrough D B d := by
  constructor
  · exact fun he _ hn i => (h i).extension.boundary_unique (k i).extension (he hn i)
  intro he n hn i z hz
  rw [(h i).agrees hz,(k i).agrees hz,he hn i]

theorem Represents.balanced_iff (h : Represents F D) (k : Represents G B)
    (V : Windows (Index r)) (d : ℕ) :
    EqualSamples F G V (Balanced d) ↔ SameThrough D B d :=
  (AnalyticData.balanced_iff (Represents.holomorphic h d) (Represents.holomorphic k d) V).trans
    (Represents.agree_iff h k d)

end TensorWightman.QFT.AnalyticData
