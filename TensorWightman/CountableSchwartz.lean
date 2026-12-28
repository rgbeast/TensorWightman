module

public import TensorWightman.SpectralTests
public import TensorWightman.CountableMatrices

@[expose] public section

/-!
# Countable families of joint tests

Products of translates of the normalized shrinking bumps have dense
complex span. In particular each joint Schwartz space, and each of
its support-constrained subspaces with the induced topology, has a
countable dense family. These choices are independent of the kernels.
-/

noncomputable section
open Function Set Filter Topology TopologicalSpace
open scoped Real InnerProductSpace ComplexConjugate Uniformity

namespace TensorWightman.QFT
open Profile Tube Reconstruction JointVacuum
open Corr (SpaceTest)

namespace JointVacuum
variable {n : ℕ}

def bumps (n N : ℕ) (q : Fin n → Cluster.samples N) : JointTest n :=
  product (fun j => (q j).val)

theorem bumps_determine (N : ℕ) (T : JointTest n →L[ℂ] ℂ)
    (h : ∀ q, T (bumps n N q) = 0) : T = 0 := by
  have aux (s : Finset (Fin n)) (f : Fin n → SpaceTest)
      (hf : ∀ j, j ∉ s → f j ∈ Cluster.samples N) : T (product f) = 0 := by
    induction s using Finset.induction_on generalizing f with
    | empty => exact h (fun j => ⟨f j,hf j (Finset.notMem_empty j)⟩)
    | @insert j s _hj ih =>
      obtain ⟨A,hA⟩ := elementary_slot f j
      let W := T.comp ((toPosition n).toContinuousLinearMap.comp A)
      have hw (g : SpaceTest) : W g = T (product (update f j g)) := by
        change T (toPosition n (A g)) = _
        rw [← hA,position_elementary]
      have hz : W (f j) = 0 := by
        apply Cluster.samples_determine N W
        intro g hg
        rw [hw]
        apply ih
        intro k hk
        by_cases he : k = j
        · subst k
          simpa using! hg
        rw [update_of_ne he]
        exact hf k (by simp [he,hk])
      rwa [hw,update_eq_self] at hz
  apply product_ext
  exact fun f => aux Finset.univ f (by simp)

theorem bumps_dense (n N : ℕ) :
    Dense (Submodule.span ℂ (range (bumps n N)) : Set (JointTest n)) :=
  Tests.dense_of_zero (fun T h => bumps_determine N T (fun q => h _ ⟨q,rfl⟩))

theorem second_countable (n : ℕ) : SecondCountableTopology (JointTest n) := by
  let : Countable (Cluster.samples 0) := Cluster.samples_countable 0
  let : SeparableSpace (JointTest n) :=
    (bumps_dense n 0).isSeparable_iff.mp ((countable_range _).isSeparable.span)
  let : (𝓤 (JointTest n)).IsCountablyGenerated := Schwartz.countable_uniformity
  exact UniformSpace.secondCountable_of_separable _

theorem momentum_second_countable (n : ℕ) : SecondCountableTopology (RawTest n) := by
  let := second_countable n
  exact (toPosition n).toHomeomorph.isEmbedding.secondCountableTopology

/-- Orbits of elementary tests are continuous, including at arity zero. -/
theorem product_continuous (n : ℕ) : Continuous (@product n) := by
  suffices Continuous (@elementary n) by
    simpa only [comp_def,position_elementary] using! (toPosition n).continuous.comp this
  induction n with
  | zero =>
    rw [show @elementary 0 = fun _ => Lists.one from funext fun f => rfl]
    exact continuous_const
  | succ n ih =>
    have ht : Continuous (fun f : Fin (n+1) → SpaceTest => Fin.tail f) :=
      continuous_pi fun j => continuous_apply j.succ
    have h0 : Continuous (fun f : Fin (n+1) → SpaceTest => transform (f 0)) :=
      transform.continuous.comp (continuous_apply 0)
    refine ((Lists.pack n).continuous.comp
      (Tests.tensor_cont.comp (h0.prodMk (ih.comp ht)))).congr ?_
    exact fun f => (elementary_succ f).symm

end JointVacuum

theorem Reconstruction.Frame.second_countable : SecondCountableTopology Frame := by
  let : SecondCountableTopology Last.Endomᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isEmbedding.secondCountableTopology
  let : SecondCountableTopology Last.Endomˣ := Units.isInducing_embedProduct.secondCountableTopology
  let : SecondCountableTopology Last.Proper :=
    TopologicalSpace.Subtype.secondCountableTopology _
  exact Frame.chart.isEmbedding.secondCountableTopology

namespace ComponentData.Testing

def test (n : ℕ) : ℕ → JointTest n := by
  letI := JointVacuum.second_countable n
  exact denseSeq _

theorem tests_dense (n : ℕ) : DenseRange (test n) := by
  let := JointVacuum.second_countable n
  exact denseRange_denseSeq _

def frame : ℕ → Frame := by
  letI := Frame.second_countable
  letI : Nonempty Frame := ⟨1⟩
  exact denseSeq _

theorem frames_dense : DenseRange frame := by
  let := Frame.second_countable
  let : Nonempty Frame := ⟨1⟩
  exact denseRange_denseSeq _

abbrev Exchange {n : ℕ} (k : Fin (n+1)) :=
  {F : JointTest (n+2) // HasCompactSupport ⇑F ∧ tsupport F ⊆ spacelike k}

abbrev Outside (n : ℕ) :=
  {F : RawTest n // HasCompactSupport ⇑F ∧
    ∀ z ∈ conservedCone n, ⇑F =ᶠ[𝓝 z] (fun _ => 0)}

def exchange {n : ℕ} (k : Fin (n+1)) : ℕ → Exchange k := by
  letI := JointVacuum.second_countable (n+2)
  letI : SecondCountableTopology (Exchange k) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  letI : Nonempty (Exchange k) := ⟨0,by simp [HasCompactSupport,tsupport],by simp [tsupport]⟩
  exact denseSeq _

theorem exchange_dense {n : ℕ} (k : Fin (n+1)) : DenseRange (exchange k) := by
  let := JointVacuum.second_countable (n+2)
  let : SecondCountableTopology (Exchange k) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  let : Nonempty (Exchange k) := ⟨0,by simp [HasCompactSupport,tsupport],by simp [tsupport]⟩
  exact denseRange_denseSeq _

def outside (n : ℕ) : ℕ → Outside n := by
  letI := momentum_second_countable n
  letI : SecondCountableTopology (Outside n) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  letI : Nonempty (Outside n) := ⟨0,by simp [HasCompactSupport,tsupport],fun _ _ => EventuallyEq.rfl⟩
  exact denseSeq _

theorem outside_dense (n : ℕ) : DenseRange (outside n) := by
  let := momentum_second_countable n
  let : SecondCountableTopology (Outside n) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  let : Nonempty (Outside n) := ⟨0,by simp [HasCompactSupport,tsupport],fun _ _ => EventuallyEq.rfl⟩
  exact denseRange_denseSeq _

end ComponentData.Testing
end TensorWightman.QFT
