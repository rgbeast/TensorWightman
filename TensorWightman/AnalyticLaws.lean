module

public import TensorWightman.AnalyticSamples
public import TensorWightman.FrameTrace
public import TensorWightman.TimeFirstAxioms

@[expose] public section

/-!
# Covariance and locality for analytic input

The finite tensor transformation is a pointwise equation inside the
tube. Local commutativity is a vanishing weak boundary difference on
adjacent spacelike tests. The same approach direction can be used for
all tests and all swaps at a given order.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.AnalyticData
open Profile Tube JointVacuum Reconstruction EuclideanStates
open Fields (Index)
open ComponentData (Kernels Indices reindex CovariantAt LocalAt LawsThrough)
open Scalar.TimeFirst (Test transport square separated_iff swap_transport)
open Forward (afterFirst ComplexPoints Directions frameMap evaluate domain)

variable {Tag : Type} {r : Tag → ℕ} {D : Kernels r} {F : Family r} {n : ℕ}

def Covariant (F : Family r) : Prop :=
  ∀ {n : ℕ} (g : Frame) (i : Fin n → Index r) (z : ComplexPoints n), z ∈ domain (afterFirst n) →
    (∑ b : Indices i, (∏ k, TensorLabels.coefficient (i k) (b k) g.lin) *
      F (reindex i b) (frameMap g z)) = F i z

theorem Represents.covariant_iff (h : Represents F D) :
    Covariant F ↔ ∀ n, CovariantAt D n := by
  have e (n : ℕ) (g : Frame) (i : Fin n → Index r) :=
    Forward.frame_iff (fun b => h (reindex i b)) (h i) g
      (fun b => ∏ k, TensorLabels.coefficient (i k) (b k) g.lin)
  exact ⟨fun k n g i => (e n g i).mp (fun {_} hz => k g i _ hz),
    fun k {n} g i _ hz => (e n g i).mpr (k n g i) hz⟩

def Local (F : Family r) : Prop :=
  ∀ n : ℕ, ∃ y ∈ Directions (afterFirst (n+2)),
    ∀ (i : Fin (n+2) → Index r) (k : Fin (n+1)) (f g : Test (n+2)),
      (∀ x, f x ≠ 0 → 0 < square (x k.castSucc - x k.succ)) →
      (∀ x, g x = f (x ∘ adjacent k)) →
      Tendsto (fun s => evaluate (F i) y f s - evaluate (F (i ∘ adjacent k)) y g s)
        (𝓝[>] 0) (𝓝 0)

theorem Represents.local_iff (h : Represents F D) : Local F ↔ ∀ n, LocalAt D n := by
  constructor
  · intro hl n i k
    obtain ⟨y,hy,he⟩ := hl n
    apply (swap_iff _ _ _).mpr
    intro A hA
    obtain ⟨f,rfl⟩ := (transport _).surjective A
    obtain ⟨g,hg⟩ := (transport _).surjective (permute (adjacent k) (transport _ f))
    rw [← hg]
    exact sub_eq_zero.mp (tendsto_nhds_unique
      (((h i).boundary.ray hy f).sub ((h _).boundary.ray hy g))
      (he i k f g ((separated_iff k f).mpr hA) ((swap_transport k f g).mpr hg)))
  intro hl n
  obtain ⟨y,hy⟩ := Forward.directions_nonempty (afterFirst (n+2))
  refine ⟨y,hy,fun i k f g hf hg => ?_⟩
  have he := (swap_iff k _ _).mp (hl n i k) _ ((separated_iff k f).mp hf)
  rw [← (swap_transport k f g).mp hg] at he
  have ht := ((h i).boundary.ray hy f).sub ((h (i ∘ adjacent k)).boundary.ray hy g)
  simpa only [he,sub_self] using! ht

theorem Represents.laws_iff (h : Represents F D) :
    (Normalized F ∧ Covariant F ∧ Local F) ↔ ∀ d, LawsThrough D d := by
  rw [Represents.normalized_iff h,Represents.covariant_iff h,Represents.local_iff h]
  exact ⟨fun ⟨hn,hc,hl⟩ _ => ⟨hn,fun {n} _ => hc n,fun {n} _ => hl n,
    fun _ => Represents.spectrum h⟩,fun k => ⟨(k 0).normalized,fun n => (k n).covariance le_rfl,
      fun n => (k (n+2)).locality le_rfl⟩⟩

end TensorWightman.QFT.AnalyticData
