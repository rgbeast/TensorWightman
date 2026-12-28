module

public import TensorWightman.JointFormal

@[expose] public section

/-!
# Concatenation on vacuum packets

For any two packets the concatenated vacuum vector belongs to the
graph of the first operator, closed from the polynomial domain, over
the second vacuum vector. The second test need not be a tensor product.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT
open Profile Tube Reconstruction JointVacuum
open ComponentData (ComponentList TestPacket packetStar)
open Fields (Index)
open Corr (SpaceTest)

variable {Tag : Type} {r : Tag → ℕ} {n m : ℕ}

namespace JointVacuum

def tensorLeft (m : ℕ) (G : JointTest m) (n : ℕ) : JointTest n →L[ℂ] JointTest (n+m) :=
  (crossLeft (Lists.Cut.atLength n m) G).comp (daggerTest n)

def tensorRight (F : JointTest n) (m : ℕ) : JointTest m →L[ℂ] JointTest (n+m) :=
  crossRight (Lists.Cut.atLength n m) (daggerTest n F)

lemma tensor_left (G : JointTest m) (F : JointTest n) : tensorLeft m G n F = tensor F G := rfl
lemma tensor_right (F : JointTest n) (G : JointTest m) : tensorRight F m G = tensor F G := rfl

theorem product_mem {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P : Submodule ℂ E) (hc : IsClosed (P : Set E)) (A : JointTest n →L[ℂ] E)
    (h : ∀ f, A (product f) ∈ P) (F : JointTest n) : A F ∈ P := by
  let B := A.comp (toPosition n).toContinuousLinearMap
  have he : Submodule.span ℂ (Set.range (@Lists.simple n)) ≤ P.comap B.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨f,rfl⟩
    change A (toPosition n (Lists.simple f)) ∈ P
    rw [position_simple]
    exact h _
  have hm : A (toPosition n (toMomentum n F)) ∈ P :=
    closure_minimal (show (Submodule.span ℂ (Set.range (@Lists.simple n)) : Set (RawTest n))
      ⊆ B ⁻¹' (P : Set E) from he) (hc.preimage B.continuous) (Lists.dense n (toMomentum n F))
  rwa [position_momentum] at hm

end JointVacuum

namespace ComponentData

def concatenate (a b : TestPacket r) : TestPacket r :=
  ⟨a.size+b.size,Fin.append a.labels b.labels,JointVacuum.tensor a.test b.test⟩

def elementaryPacket (l : ComponentList r) : TestPacket r :=
  ⟨l.length,Prod.fst ∘ l.get,product (Prod.snd ∘ l.get)⟩

lemma elementary_at (l : ComponentList r) :
    wordAt (Prod.fst ∘ l.get) (Prod.snd ∘ l.get) = l :=
  List.ofFn_get l

end ComponentData

namespace OperatorTheory.System
open ComponentData (concatenate elementaryPacket elementary_at)
variable (X : System r)

def packet (a : TestPacket r) : X.E := X.joint X.Ω a.labels a.test

lemma packet_product (i : Fin n → Index r) (f : Fin n → SpaceTest) :
    X.packet ⟨n,i,product f⟩ = X.ket (wordAt i f) :=
  X.joint_product _ i f

lemma elementary (l : ComponentList r) : X.packet (elementaryPacket l) = X.ket l := by
  rw [elementaryPacket,X.packet_product,elementary_at]

lemma packet_vacuum : X.packet (ComponentData.vacuum r) = X.S.Ω := by
  rw [ComponentData.vacuum,X.packet_product,wordAt_zero]
  rfl

lemma append_letters (i : Fin n → Index r) (j : Fin m → Index r)
    (f : Fin n → SpaceTest) (g : Fin m → SpaceTest) (x : X.domain) :
    X.letters (X.letters x j g) i f = X.letters x (Fin.append i j) (Fin.append f g) := by
  rw [← X.operator_letters,← X.operator_letters,← X.operator_letters,append_at,
    X.operator_append]

lemma joint_letters (i : Fin n → Index r) (j : Fin m → Index r)
    (F : JointTest n) (g : Fin m → SpaceTest) (x : X.domain) :
    X.joint (X.letters x j g) i F =
      X.joint x (Fin.append i j) (tensor F (product g)) := by
  have he : X.joint (X.letters x j g) i =
      (X.joint x (Fin.append i j)).comp (tensorLeft m (product g) n) := by
    apply product_ext
    intro f
    rw [ContinuousLinearMap.comp_apply,tensor_left,tensor_products,X.joint_product,
      X.joint_product,X.append_letters]
  exact DFunLike.congr_fun he F

def packetOperator (a : TestPacket r) : X.E →ₗ.[ℂ] X.E :=
  X.onPolynomials a.labels a.test

theorem packet_formal (a : TestPacket r) :
    (X.packetOperator a).IsFormalAdjoint (X.packetOperator (packetStar a)) :=
  X.polynomial_formal _ _

theorem packet_closable (a : TestPacket r) : (X.packetOperator a).IsClosable :=
  X.polynomial_closable _ _

theorem packet_graph (a b : TestPacket r) :
    (X.packet b,X.packet (concatenate a b)) ∈ (X.packetOperator a).closure.graph := by
  obtain ⟨m,j,G⟩ := b
  let B := (X.joint X.Ω (Fin.append a.labels j)).comp (tensorRight a.test m)
  refine product_mem _ (X.packet_closable a).closure_isClosed
    ((X.joint X.Ω j).prod B) (fun g => ?_) G
  apply LinearPMap.le_graph_of_le (X.packetOperator a).le_closure
  apply (LinearPMap.mem_graph_iff _).mpr
  refine ⟨⟨X.ket (wordAt j g),X.ket_mem _⟩,(X.joint_product X.Ω j g).symm,?_⟩
  exact X.joint_letters a.labels j a.test g X.Ω

end OperatorTheory.System
end TensorWightman.QFT
