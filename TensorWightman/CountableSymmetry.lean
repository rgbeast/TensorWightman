module

public import TensorWightman.CountableSchwartz

@[expose] public section

/-!
# Countable covariance, locality and spectrum tests

Support restrictions are imposed before choosing a dense sequence.
The change of Lorentz frame is checked first on a dense sequence of
frames, then extended using products of one-point test functions.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.ComponentData.Testing
open Profile Tube Reconstruction JointVacuum
open Fields (Index)
open TensorLabels (component coefficient)
open Corr (SpaceTest)

variable {Tag : Type} {r : Tag → ℕ} {n : ℕ} (D : Kernels r)

def covariant (i : Fin n → Index r) (a b : ℕ) : Prop :=
  (∑ j : Indices i, (∏ k, TensorLabels.coefficient (i k) (j k) (frame a).lin) *
    D (reindex i j) (act n (frame a) (test n b))) = D i (test n b)

def localSwap (i : Fin (n+2) → Index r) (k : Fin (n+1)) (a : ℕ) : Prop :=
  D i (exchange k a).val =
    D (i ∘ adjacent k) (permute (adjacent k) (exchange k a).val)

def support (i : Fin n → Index r) (a : ℕ) : Prop :=
  D i (toPosition n (outside n a).val) = 0

variable (X : Data r)

lemma continuous_contraction (i : Fin n → Index r) (f : Fin n → SpaceTest) :
    Continuous (fun g : Frame => X.transformed g i (product f)) := by
  have ht : Continuous (fun g : Frame => act n g (product f)) := by
    simp_rw [act_product]
    exact (product_continuous n).comp (continuous_pi fun k => Frame.continuous_test (f k))
  unfold Data.transformed
  apply continuous_finsetSum
  intro j _
  exact (continuous_finsetProd _ fun k _ =>
    (TensorLabels.coefficient_continuous (i k) (j k)).comp Frame.continuous_lin).mul
    ((X.D (reindex i j)).continuous.comp ht)

theorem covariant_iff :
    (∀ {n : ℕ} (i : Fin n → Index r) (a b : ℕ), covariant X.D i a b) ↔ X.Covariant := by
  refine ⟨fun h => ?_,fun h _ i a b => h (frame a) i (test _ b)⟩
  intro n g i F
  have ht (a : ℕ) (G : JointTest n) : X.transformed (frame a) i G = X.D i G := by
    refine (tests_dense n).induction_on G (p := fun H =>
      X.transformed (frame a) i H = X.D i H) ?_ (h i a)
    apply isClosed_eq _ (X.D i).continuous
    unfold Data.transformed
    exact continuous_finsetSum _ fun j _ => continuous_const.mul
      ((X.D (reindex i j)).continuous.comp (act n (frame a)).continuous)
  rw [← X.transform_formula]
  let T := X.lifted ((TensorLabels.labels r).onLabel g ∘ (component ∘ i))
  suffices T.comp (act n g) = X.D i from DFunLike.congr_fun this F
  apply product_ext
  intro f
  change X.lifted _ (act n g (product f)) = X.D i (product f)
  rw [X.transform_formula]
  exact frames_dense.induction_on g (p := fun z => X.transformed z i (product f) = X.D i (product f))
    (isClosed_eq (continuous_contraction X i f) continuous_const) (fun a => ht a _)

theorem local_iff :
    (∀ {n : ℕ} (i : Fin (n+2) → Index r) (k : Fin (n+1)) (a : ℕ), localSwap X.D i k a) ↔
    X.Local := by
  refine ⟨fun h => ?_,fun h _ i k a => h i k _ (exchange k a).2.1 (exchange k a).2.2⟩
  intro n i k F hc hs
  exact (exchange_dense k).induction_on ⟨F,hc,hs⟩ (p := fun G =>
    X.D i G.val = X.D (i ∘ adjacent k) (permute (adjacent k) G.val))
    (isClosed_eq ((X.D i).continuous.comp continuous_subtype_val)
      ((X.D _).continuous.comp ((permute (adjacent k)).continuous.comp continuous_subtype_val)))
    (h i k)

theorem support_iff :
    (∀ {n : ℕ} (i : Fin n → Index r) (a : ℕ), support X.D i a) ↔ X.Spectrum := by
  refine ⟨fun h => ?_,fun h _ i a => h i _ (outside _ a).2.1 (outside _ a).2.2⟩
  intro n i F hc hz
  exact (outside_dense n).induction_on ⟨F,hc,hz⟩ (p := fun G => X.D i (toPosition n G.val) = 0)
    (isClosed_eq ((X.D i).continuous.comp ((toPosition n).continuous.comp continuous_subtype_val))
      continuous_const) (h i)

end TensorWightman.QFT.ComponentData.Testing
