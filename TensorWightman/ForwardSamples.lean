module

public import TensorWightman.ForwardWick

@[expose] public section

/-!
# Reflected Gram entries as interior values of the holomorphic kernels

The sample is taken in absolute coordinates, after reflection and
reversal of the first block. Its first imaginary time can be negative.
The larger difference tube is therefore the natural domain.
-/

noncomputable section
open Set Function Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT
open Profile Tube Multi JointVacuum EuclideanStates
open Fields (Index)
open Lists (Cut)
open Forward (afterFirst)

namespace Forward
open ComponentData (laplaceTest)

variable {l n m : ℕ} {T U : Functional l}

/-- The point in the difference tube associated with the given cut. -/
def reflectedPoint (C : Cut n m l) (x : Points n) (y : Points m) : ComplexPoints l :=
  wick (C.reflectJoin (x,y))

lemma reflected_mem (C : Cut n m l) {x : Points n} {y : Points m}
    (hx : x ∈ chamber n) (hy : y ∈ chamber m) :
    reflectedPoint C x y ∈ domain (afterFirst l) :=
  wick_ordered (C.reflectJoin_ordered hx hy)

theorem reflected_value (h : ShiftInvariant T) (hs : TailSupport T)
    (C : Cut n m l) {x : Points n} {y : Points m} (hx : x ∈ chamber n) (hy : y ∈ chamber m) :
    kernel (afterFirst l) T (reflectedPoint C x y) =
      T (laplaceTest (C.fuse (delta n x) (delta m y))) := by
  rw [reflectedPoint,wick_anchored h hs (C.reflectJoin_ordered hx hy),anchored,C.reflectJoin_gaps]
  rfl

theorem reflected_unique (C : Cut n m l) (V : Window n) (W : Window m)
    (ht : ShiftInvariant T) (hu : ShiftInvariant U) (st : TailSupport T) (su : TailSupport U)
    (he : ∀ q : ComponentData.RationalPoints n, ComponentData.embed q ∈ V.region →
      ∀ r : ComponentData.RationalPoints m, ComponentData.embed r ∈ W.region →
        let z := reflectedPoint C (ComponentData.embed q) (ComponentData.embed r)
        kernel (afterFirst l) T z = kernel (afterFirst l) U z) : T = U := by
  apply reflected_injective C V W ht hu st su
  intro q hq r hr
  have hv := he q hq r hr
  dsimp only at hv
  rw [reflected_value ht st C (V.inside hq) (W.inside hr),
    reflected_value hu su C (V.inside hq) (W.inside hr)] at hv
  exact hv

end Forward

namespace ComponentData
open Forward (reflectedPoint reflected_mem reflected_value)

variable {Tag : Type} {r : Tag → ℕ} {D : Kernels r} {V : Windows (Index r)}

def samplePoint (s t : Sample V) : Forward.ComplexPoints (s.1+t.1) :=
  reflectedPoint (Cut.atLength s.1 t.1) (embed s.2.2.val) (embed t.2.2.val)

lemma sample_mem (s t : Sample V) : samplePoint s t ∈ Forward.domain (afterFirst (s.1+t.1)) :=
  reflected_mem (Cut.atLength s.1 t.1)
    ((V _).inside s.2.2.property) ((V _).inside t.2.2.property)

theorem Kinematics.reflection_kernel (h : Kinematics D) (s t : Sample V) :
    reflectionEntry D s t = reflectionPhase s.2.1 t.2.1 *
      Forward.kernel (afterFirst (s.1+t.1))
        (D ((Cut.atLength s.1 t.1).join s.2.1 t.2.1)) (samplePoint s t) := by
  rw [reflectionEntry_eq,samplePoint,reflected_value (h.invariant _)
    (tails_of_conserved (h.spectrum _)) _ ((V _).inside s.2.2.property)
    ((V _).inside t.2.2.property)]

theorem WightmanAxioms.gram_kernel (h : WightmanAxioms D) (s t : Sample V) :
    (h.sampled V).gram s t = reflectionPhase s.2.1 t.2.1 *
      Forward.kernel (afterFirst (s.1+t.1))
        (D ((Cut.atLength s.1 t.1).join s.2.1 t.2.1)) (samplePoint s t) :=
  (h.reflectionEntry_eq s t).symm.trans (h.kinematics.reflection_kernel s t)

end ComponentData
end TensorWightman.QFT
