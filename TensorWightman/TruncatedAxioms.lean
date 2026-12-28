module

public import TensorWightman.ReflectionPositive
public import TensorWightman.FiniteConvergence

@[expose] public section

/-!
# Truncations of a tensor distribution hierarchy

The order parameter counts fields, including both sides of a Gram
entry. At order N the largest square tested has degree floor(N/2).
No extension to a positive infinite hierarchy is part of the definition.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.ComponentData
open Profile Tube Reconstruction JointVacuum EuclideanStates
open Fields (Index)

variable {Tag : Type} {r : Tag → ℕ} {D B : Kernels r} {d n e : ℕ}

def CovariantAt (D : Kernels r) (n : ℕ) : Prop :=
  ∀ (g : Frame) (i : Fin n → Index r) (F : JointTest n),
    (∑ b : Indices i, (∏ k, TensorLabels.coefficient (i k) (b k) g.lin) *
      D (reindex i b) (act n g F)) = D i F

theorem CovariantAt.invariant (h : CovariantAt D n) (i : Fin n → Index r) :
    ShiftInvariant (D i) := by
  intro a F
  have he := h (Frame.move a) i F
  have hz := h (Frame.move 0) i (translate n a F)
  have ht : translate n 0 (translate n a F) = translate n a F := by
    apply SchwartzMap.ext
    intro x
    rw [translate_apply]
    simp
  simp only [act_translate,ht] at he hz
  exact hz.symm.trans he

def LocalAt (D : Kernels r) (n : ℕ) : Prop :=
  ∀ (i : Fin (n+2) → Index r) (k : Fin (n+1)) (F : JointTest (n+2)),
    HasCompactSupport ⇑F → tsupport F ⊆ spacelike k →
      D i F = D (i ∘ adjacent k) (permute (adjacent k) F)

structure SpectralThrough (D : Kernels r) (d : ℕ) : Prop where
  invariant : ∀ {n : ℕ}, n ≤ d → ∀ i : Fin n → Index r, ShiftInvariant (D i)
  spectrum : ∀ {n : ℕ}, n ≤ d → ∀ i : Fin n → Index r, Conserved (D i)

structure LawsThrough (D : Kernels r) (d : ℕ) : Prop where
  normalized : ∀ i : Fin 0 → Index r, D i (product 0) = 1
  covariance : ∀ {n : ℕ}, n ≤ d → CovariantAt D n
  locality : ∀ {n : ℕ}, n + 2 ≤ d → LocalAt D n
  spectrum : ∀ {n : ℕ}, n ≤ d → ∀ i : Fin n → Index r, Conserved (D i)

structure Truncated (D : Kernels r) (d : ℕ) : Prop extends LawsThrough D d where
  positivity : PositiveOn D (· ≤ d / 2)

theorem LawsThrough.spectral (h : LawsThrough D d) : SpectralThrough D d :=
  ⟨fun hn => (h.covariance hn).invariant,h.spectrum⟩

theorem SpectralThrough.mono (h : SpectralThrough D d) (he : e ≤ d) : SpectralThrough D e :=
  ⟨fun hn => h.invariant (hn.trans he),fun hn => h.spectrum (hn.trans he)⟩

theorem PositiveOn.mono {P Q : ℕ → Prop} (h : PositiveOn D P) (he : ∀ n, Q n → P n) :
    PositiveOn D Q :=
  fun s a c => h s (fun i => ⟨(a i).val,he _ (a i).property⟩) c

theorem Truncated.mono (h : Truncated D d) (he : e ≤ d) : Truncated D e := by
  refine ⟨⟨h.normalized,fun hn => h.covariance (hn.trans he),
    fun hn => h.locality (hn.trans he),fun hn => h.spectrum (hn.trans he)⟩,?_⟩
  exact PositiveOn.mono h.positivity (fun _ _ => by omega)

theorem Kinematics.truncated (h : Kinematics D) (d : ℕ) : Truncated D d := by
  refine ⟨⟨h.normalized,fun _ => h.covariance,fun _ => h.locality,fun _ => h.spectrum⟩,?_⟩
  intro I s a c
  simp only [mixed_ordered]
  exact h.positivity s (fun i => (a i).val) c

theorem truncated_iff (V : Windows (Index r)) :
    Truncated D d ↔ LawsThrough D d ∧ ReflectionPositive D V (· ≤ d / 2) := by
  have eq (h : LawsThrough D d) := reflection_through_iff V (d/2)
    (D := D) (fun hn => h.spectrum (hn.trans (by omega)))
    (fun hn => h.spectral.invariant (hn.trans (by omega)))
  exact ⟨fun h => ⟨h.toLawsThrough,(eq h.toLawsThrough).mp h.positivity⟩,
    fun h => ⟨h.1,(eq h.1).mpr h.2⟩⟩

theorem kinematics_reflection_iff (V : Windows (Index r)) :
    Kinematics D ↔ (∀ d, LawsThrough D d) ∧
      MatrixPositive (fun s t : Sample V => reflectionEntry D s t) := by
  have eq (h : ∀ d, LawsThrough D d) := full_reflection_iff (D := D) V
    (fun {n} => (h n).spectrum le_rfl) (fun {n} => (h n).spectral.invariant le_rfl)
  constructor
  · intro h
    have hl := fun d => (h.truncated d).toLawsThrough
    exact ⟨hl,(eq hl).mp h.positivity⟩
  rintro ⟨h,hp⟩
  exact ⟨(h 0).normalized,(eq h).mpr hp,fun {n} => (h n).covariance le_rfl,
    fun {n} => (h (n+2)).locality le_rfl,fun {n} => (h n).spectrum le_rfl⟩

theorem wightman_reflection_iff (V : Windows (Index r)) :
    WightmanAxioms D ↔ (∀ d, LawsThrough D d) ∧
      (∀ a, checkProbe (fun s t : Sample V => reflectionEntry D s t) a) ∧ Clustering D := by
  rw [← matrix_countable,← and_assoc,← kinematics_reflection_iff]
  exact ⟨fun h => ⟨h.kinematics,h.cluster⟩,fun ⟨h,hc⟩ =>
    ⟨h.normalized,h.positivity,h.covariance,h.locality,h.spectrum,hc⟩⟩

end TensorWightman.QFT.ComponentData
