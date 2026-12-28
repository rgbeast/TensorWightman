module

public import TensorWightman.ForwardUniqueness
public import TensorWightman.ForwardSamples

@[expose] public section

/-!
# Evaluation via any absolute forward-tube representative

A common imaginary translation moves each point of the difference
tube into the smaller absolute tube. The distributional trace along
one interior ray determines all such evaluations, including Gram data.
-/

noncomputable section
open Set Function Filter Topology
open scoped Real

namespace TensorWightman.QFT
open Profile Tube JointVacuum
open Fields (Index)
open EuclideanStates

namespace Forward

variable {n : ℕ} {T : Functional n} {z : ComplexPoints n} {G : ComplexPoints n → ℂ}

theorem translate_to_absolute (hz : z ∈ domain (afterFirst n)) :
    ∃ u : Fin 4 → ℂ, (∀ μ, (u μ).re = 0) ∧ shift z u ∈ domain univ := by
  cases n with
  | zero => exact ⟨0,fun _ => rfl,fun i => Fin.elim0 i⟩
  | succ n =>
    obtain ⟨y,hy⟩ := directions_nonempty (univ : Set (Fin (n+1)))
    let v := y 0 - imagPart z 0
    let u := fun μ => (v μ : ℂ) * Complex.I
    have hu : imagPart (shift z u) = imagPart z + (fun _ => v) := by
      rw [(shift_parts z u).2]
      simp [u]
    refine ⟨u,fun _ => by simp [u],?_⟩
    intro i _
    rw [hu]
    by_cases hi : i.val = 0
    · have he : i = 0 := Fin.ext hi
      subst i
      have h0 : imagPart z 0 + v = y 0 := by rw [add_comm]; exact sub_add_cancel _ _
      simpa only [margin,step,Fin.val_zero,dite_eq_left,Pi.add_apply,h0] using! hy 0 (mem_univ _)
    rw [margin,step_shift _ _ hi]
    exact hz i hi

theorem absolute_value (hs : Supported (afterFirst n) T) (ht : TailSupport T)
    (hi : ShiftInvariant T) (hg : DifferentiableOn ℂ G (domain univ))
    {y : RealPoints n} (hy : y ∈ Directions univ) (he : Trace G y T)
    {u : Fin 4 → ℂ} (hu : shift z u ∈ domain univ) :
    G (shift z u) = kernel (afterFirst n) T z := by
  have h := hs.extension.restrict (subset_univ _)
  have e := he.unique (h.trace hy) hy hg h.holomorphic
  have hz := (shift_domain z u).mp (domain_anti (subset_univ _) hu)
  exact (e hu).trans (kernel_shift hi ht hz u)

theorem Extension.continuation (h : Extension univ T G) (hs : Supported (afterFirst n) T) :
    ∃ H, Extension (afterFirst n) T H ∧ EqOn H G (domain univ) ∧
      ∀ K, Extension (afterFirst n) T K → EqOn K H (domain (afterFirst n)) :=
  ⟨_,hs.extension,(hs.extension.restrict (subset_univ _)).unique h,
    fun _ hk => hk.unique hs.extension⟩

end Forward

namespace ComponentData
open Forward (ComplexPoints domain shift)

variable {Tag : Type} {r : Tag → ℕ} {D : Kernels r}
    {V : Windows (Index r)} {n : ℕ}

theorem Kinematics.absolute_value (h : Kinematics D) (i : Fin n → Index r)
    {G : ComplexPoints n → ℂ} (hg : Forward.Extension univ (D i) G)
    {z : ComplexPoints n} {u : Fin 4 → ℂ} (hu : shift z u ∈ domain univ) :
    G (shift z u) = Forward.kernel (Forward.afterFirst n) (D i) z := by
  obtain ⟨y,hy⟩ := Forward.directions_nonempty (univ : Set (Fin n))
  exact Forward.absolute_value (Forward.conserved_support (h.spectrum i))
    (tails_of_conserved (h.spectrum _)) (h.invariant _) hg.holomorphic hy (hg.trace hy) hu

theorem WightmanAxioms.gram_absolute (h : WightmanAxioms D) (s t : Sample V)
    {G : ComplexPoints (s.1+t.1) → ℂ}
    (hg : Forward.Extension univ (D ((Lists.Cut.atLength s.1 t.1).join s.2.1 t.2.1)) G) :
    ∃ u : Fin 4 → ℂ, (∀ μ, (u μ).re = 0) ∧ shift (samplePoint s t) u ∈ domain univ ∧
      (h.sampled V).gram s t = reflectionPhase s.2.1 t.2.1 * G (shift (samplePoint s t) u) := by
  obtain ⟨u,hu,he⟩ := Forward.translate_to_absolute (sample_mem s t)
  exact ⟨u,hu,he,by rw [h.kinematics.absolute_value _ hg he,h.gram_kernel]⟩

end ComponentData
end TensorWightman.QFT
