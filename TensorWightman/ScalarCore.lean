module

public import TensorWightman.OperatorDistributions
public import TensorWightman.JointBoundary

@[expose] public section

/-!
# The unlabelled scalar specialization

There is a single species of rank zero. Its component tuples carry no
information in any arity. We eliminate all component contractions and
labels and recover the operator theorem for ordinary scalar distributions
in three spatial dimensions.
-/

noncomputable section
open Set Filter Function Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.Scalar
open Profile Reconstruction JointVacuum ComponentData
open Fields (Index)

abbrev Family := ∀ n : ℕ, Functional n
abbrev Packet := Σ n : ℕ, JointTest n

abbrev rank : Unit → ℕ := fun _ => 0
def label : Index rank := ⟨(),Fin.elim0⟩

lemma unique_label (i : Index rank) : i = label := by
  obtain ⟨⟨⟩,a⟩ := i
  exact congrArg (Sigma.mk ()) (show a = Fin.elim0 from Subsingleton.elim _ _)

def components (W : Family) : Kernels rank := fun {n} _ => W n
def forget (D : Kernels rank) : Family := fun _ => D (fun _ => label)

theorem forget_components (W : Family) : forget (components W) = W := rfl
theorem components_forget (D : Kernels rank) : @components (forget D) = @D := by
  funext n i
  exact congrArg (@D n) (funext fun k => (unique_label (i k)).symm)

def pair (W : Family) (p q : Packet) : ℂ :=
  W (p.1 + q.1) (JointVacuum.tensor (daggerTest p.1 p.2) q.2)

def AffineInvariance (W : Family) : Prop :=
  ∀ {n : ℕ} (g : Frame) (F G : JointTest n),
    (∀ x, G x = F (fun i => (g.lin.val⁻¹).val (x i - g.offset))) → W n F = W n G

def Local (W : Family) : Prop :=
  ∀ {n : ℕ} (k : Fin (n+1)) (F : JointTest (n+2)), HasCompactSupport ⇑F →
    tsupport F ⊆ spacelike k → W (n+2) F = W (n+2) (permute (adjacent k) F)

def Spectrum (W : Family) : Prop :=
  ∀ n, Carriers.OnCompact (conservedCone n)
    ((W n).comp (toPosition n).toContinuousLinearMap)

def ClusterRays (W : Family) : Prop :=
  ∀ v : H4, Last.square v < 0 → ∀ {n m : ℕ} (F : JointTest n) (G : JointTest m),
    Tendsto (fun t : ℝ => W (n+m) (JointVacuum.tensor F (translate m (t • v) G))) atTop
      (𝓝 (W n F * W m G))

/-- A scalar hierarchy in the joint spacetime and momentum conventions
of this library. Temperedness and complex linearity are in the type. -/
structure Axioms (W : Family) : Prop where
  normalized : ∀ F : JointTest 0, W 0 F = F 0
  positive : MatrixPositive (pair W)
  covariance : AffineInvariance W
  locality : Local W
  spectrum : Spectrum W
  cluster : ClusterRays W

variable {W : Family} {n : ℕ}

lemma contraction (W : Family) (g : Frame) (i : Fin n → Index rank) (F : JointTest n) :
    (∑ b : Indices i, (∏ k, TensorLabels.coefficient (i k) (b k) g.lin) *
      components W (reindex i b) (act n g F)) = W n (act n g F) := by
  have he (k : Fin n) (b : Indices i) :
      TensorLabels.coefficient (i k) (b k) g.lin = 1 := by
    unfold TensorLabels.coefficient Fields.weight
    exact Finset.prod_of_isEmpty _
  let z : Indices i := fun _ => Fin.elim0
  rw [Fintype.sum_eq_single z]
  · simp only [he,Finset.prod_const_one,one_mul]
    rfl
  · intro b hb
    exact (hb (Subsingleton.elim _ _)).elim

lemma AffineInvariance.iff_act :
    AffineInvariance W ↔ ∀ {n : ℕ} (g : Frame) (F : JointTest n), W n (act n g F) = W n F := by
  constructor
  · intro h n g F
    exact (h g F _ (act_apply g F)).symm
  intro h n g F G he
  have e : G = act n g F := SchwartzMap.ext fun x => (he x).trans (act_apply g F x).symm
  exact (h g F).symm.trans (congrArg (W n) e.symm)

lemma normalized_iff : (∀ F : JointTest 0, W 0 F = F 0) ↔ W 0 (product 0) = 1 := by
  constructor
  · intro h
    rw [h,empty_product]
  intro h F
  have he : F = F 0 • product 0 := by
    apply SchwartzMap.ext
    intro x
    rw [smul_apply,empty_product,smul_eq_mul,mul_one]
    exact congrArg F (Subsingleton.elim _ _)
  calc
    W 0 F = W 0 (F 0 • product 0) := congrArg (W 0) he
    _ = F 0 := by rw [map_smul,h,smul_eq_mul,mul_one]

theorem axioms_iff (W : Family) : Axioms W ↔ WightmanAxioms (components W) := by
  constructor
  · intro h
    refine ⟨fun _ => normalized_iff.mp h.normalized,?_,?_,?_,fun {_} _ => h.spectrum _,?_⟩
    · intro α s a c
      exact h.positive s (fun k => ⟨(a k).size,(a k).test⟩) c
    · intro m g i F
      rw [contraction]
      exact AffineInvariance.iff_act.mp h.covariance g F
    · intro m _ k F hf hs
      exact h.locality k F hf hs
    · intro v hv a b _ _ F G
      exact h.cluster v hv F G
  intro h
  refine ⟨normalized_iff.mpr (h.normalized Fin.elim0),?_,AffineInvariance.iff_act.mpr ?_,?_,?_,?_⟩
  · intro α s a c
    exact h.positivity s (fun k => ⟨(a k).1,fun _ => label,(a k).2⟩) c
  · intro m g F
    have hc := h.covariance g (fun _ : Fin m => label) F
    rw [contraction] at hc
    exact hc
  · intro m k F hf hs
    exact h.locality (fun _ => label) k F hf hs
  · exact fun m => h.spectrum (fun _ : Fin m => label)
  · intro v hv a b F G
    exact h.cluster v hv (fun _ => label) (fun _ => label) F G

theorem rank_zero_iff (D : Kernels rank) : WightmanAxioms D ↔ Axioms (forget D) := by
  rw [axioms_iff,components_forget]

theorem realization_iff (W : Family) :
    Axioms W ↔ ∃ X : OperatorTheory.System rank, X.Matches (components W) :=
  (axioms_iff W).trans (OperatorTheory.realization_iff _)

theorem Axioms.hermitian (h : Axioms W) (F : JointTest n) :
    W n (daggerTest n F) = conj (W n F) :=
  ((axioms_iff W).mp h).hermitian (fun _ => label) F

end TensorWightman.QFT.Scalar
