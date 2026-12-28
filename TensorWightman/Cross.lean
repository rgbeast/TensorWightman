module

public import TensorWightman.Evaluation
public import TensorWightman.JointFourier

@[expose] public section

/-!
# Conjugation and reversal on joint spacetime tests

The left block is reversed, without a sign change in spacetime.
Complex conjugation produces exactly the momentum reflection in
`System.glued`. Separate continuity extends the identity to arbitrary
joint tests in both blocks.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.JointVacuum
open Profile Tube Wightman Reconstruction
open Corr (SpaceTest)
open Last (pos)
open Lists (Cut)

variable {n m d : ℕ}

theorem schwartzHausdorff (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    T2Space (SchwartzMap X ℂ) :=
  T2Space.of_injective_continuous (f := fun f : SchwartzMap X ℂ => (⇑f : X → ℂ))
    (fun _ _ h => SchwartzMap.ext fun x => congrFun h x)
    (continuous_pi fun x => (TensorWightman.pointEvaluation x).continuous)

theorem product_extSL {E : Type} [AddCommMonoid E] [Module ℂ E]
    [TopologicalSpace E] [T2Space E] {σ : ℂ →+* ℂ}
    {T U : JointTest n →SL[σ] E}
    (h : ∀ f, T (product f) = U (product f)) : T = U := by
  have he : T.comp (toPosition n).toContinuousLinearMap =
      U.comp (toPosition n).toContinuousLinearMap := by
    apply ContinuousLinearMap.ext_on (Lists.dense n)
    rintro _ ⟨f,rfl⟩
    change T (toPosition n (Lists.simple f)) = U (toPosition n (Lists.simple f))
    rw [position_simple,h]
  apply ContinuousLinearMap.ext
  intro F
  have e : T (toPosition n (toMomentum n F)) = U (toPosition n (toMomentum n F)) :=
    DFunLike.congr_fun he (toMomentum n F)
  rwa [position_momentum] at e

def coordinates (n : ℕ) := (changeVariables (onEach pos n)).toContinuousLinearMap

/-- The two blocks of a spacetime configuration in their original orders. -/
def blocks (D : Cut n m d) (x : Positions d) : Positions n × Positions m :=
  let p := D.pieces (onEach pos.symm d x)
  (onEach pos n p.1,onEach pos m p.2)

def assemble (D : Cut n m d) :=
  (changeVariables ((onEach pos.symm d).trans D.split)).toContinuousLinearMap

/-- Test for an adjoint packet followed by an ordinary packet. -/
def cross (D : Cut n m d) (F : JointTest n) (G : JointTest m) : JointTest d :=
  assemble D (Tests.tensor (System.sharp (coordinates n F)) (coordinates m G))

lemma cross_apply (D : Cut n m d) (F : JointTest n) (G : JointTest m) (x : Positions d) :
    cross D F G x = conj (F (blocks D x).1) * G (blocks D x).2 := rfl

lemma blocks_start (x : Positions m) : (blocks (Cut.start m) x).2 = x :=
  funext fun i => pos.apply_symm_apply (x i)

lemma blocks_step (D : Cut n (m+1) d) (x : Positions d) :
    blocks D.step x = (Fin.cons ((blocks D x).2 0) (blocks D x).1,Fin.tail (blocks D x).2) := by
  apply Prod.ext
  · funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · rfl
  · rfl

lemma cross_product (D : Cut n m d) (f : Fin n → SpaceTest) (g : Fin m → SpaceTest) :
    cross D (product f) (product g) = product (D.join (Corr.adj ∘ f) g) := by
  apply SchwartzMap.ext
  intro x
  induction D with
  | start m =>
    rw [cross_apply,blocks_start,empty_product,map_one,one_mul,Cut.join]
  | step C ih =>
    have h := ih (Fin.tail f) (Fin.cons (Corr.adj (f 0)) g) x
    rw [Cut.join]
    refine Eq.trans ?_ h
    rw [cross_apply,cross_apply,blocks_step]
    simp only [product_apply,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,
      Corr.adj_apply,map_mul,Fin.tail]
    ring

def crossLeft (D : Cut n m d) (G : JointTest m) : JointTest n →L⋆[ℂ] JointTest d :=
  (assemble D).comp ((Tests.tensorLeft (coordinates m G)).comp
    (System.sharp.comp (coordinates n)))

def crossRight (D : Cut n m d) (F : JointTest n) : JointTest m →L[ℂ] JointTest d :=
  (assemble D).comp ((Tests.tensorRight (System.sharp (coordinates n F))).comp (coordinates m))

def momentumLeft (D : Cut n m d) (G : RawTest m) : RawTest n →L⋆[ℂ] RawTest d :=
  (System.combine D).comp ((Tests.tensorLeft G).comp System.sharp)

def momentumRight (D : Cut n m d) (F : RawTest n) : RawTest m →L[ℂ] RawTest d :=
  (System.combine D).comp (Tests.tensorRight (System.sharp F))

/-- Fourier compatibility of the full sesquilinear product. -/
theorem cross_momentum (D : Cut n m d) (F : JointTest n) (G : JointTest m) :
    toMomentum d (cross D F G) =
      System.glued D (toMomentum n F) (toMomentum m G) := by
  let : T2Space (RawTest d) := schwartzHausdorff _
  have hl (g : Fin m → SpaceTest) :
      (toMomentum d).toContinuousLinearMap.comp (crossLeft D (product g)) =
      (momentumLeft D (toMomentum m (product g))).comp (toMomentum n).toContinuousLinearMap := by
    apply product_extSL
    intro f
    change toMomentum d (cross D (product f) (product g)) =
      System.glued D (toMomentum n (product f)) (toMomentum m (product g))
    rw [cross_product,product_momentum,product_momentum,product_momentum,glued_elementary]
  have hr : (toMomentum d).toContinuousLinearMap.comp (crossRight D F) =
      (momentumRight D (toMomentum n F)).comp (toMomentum m).toContinuousLinearMap := by
    apply product_extSL
    intro g
    exact DFunLike.congr_fun (hl g) F
  exact DFunLike.congr_fun hr G

theorem glued_position (D : Cut n m d) (F : RawTest n) (G : RawTest m) :
    toPosition d (System.glued D F G) = cross D (toPosition n F) (toPosition m G) := by
  apply (toMomentum d).injective
  rw [momentum_position,cross_momentum,momentum_position,momentum_position]

end TensorWightman.QFT.JointVacuum
