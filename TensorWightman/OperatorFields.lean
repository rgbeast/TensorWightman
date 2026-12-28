module

public import TensorWightman.OperatorSymmetry
public import TensorWightman.OperatorLabels

@[expose] public section

/-!
# Common-domain tensor field axioms

The input has one operator-valued distribution per real component.
Weak continuity is required only between vectors in the common invariant
domain. The tensor law uses the finite matrix of each species directly.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.OperatorTheory
open Profile Reconstruction JointVacuum
open Wightman (FieldsOn Separate)
open TensorLabels (Space component labels adjoint coefficient)
open Fields (Index)
open Corr (SpaceTest)

variable {Tag : Type} {r : Tag → ℕ}

/-- Operator form of the bosonic tensor Wightman axioms. -/
structure System (r : Tag → ℕ) where
  E : Type
  [group : NormedAddCommGroup E]
  [innerSpace : InnerProductSpace ℂ E]
  [complete : CompleteSpace E]
  S : Symmetry E
  domain : Submodule ℂ E
  vacuum : S.Ω ∈ domain
  field : Operators r domain
  cyclic : Dense (Submodule.span ℂ
    (range fun l => (polynomial field ⟨S.Ω,vacuum⟩ l : E)) : Set E)
  weak : ∀ i (u v : domain), Continuous (fun f => ⟪(u : E),(field i f v : E)⟫_ℂ)
  hermitian : ∀ i f (u v : domain),
    ⟪(field i f u : E),(v : E)⟫_ℂ = ⟪(u : E),(field i (Corr.adj f) v : E)⟫_ℂ
  invariant : ∀ g, MapsTo (S.U g) (domain : Set E) domain
  covariance : ∀ g (i : Index r) f (v : domain),
    S.U g (field i f v : E) =
      ∑ j, coefficient i j g.lin •
        (field ⟨i.1,j⟩ (g.onTest f) ⟨S.U g v,invariant g v.2⟩ : E)
  locality : ∀ i j (f g : SpaceTest), HasCompactSupport ⇑f → HasCompactSupport ⇑g →
    Separate f g → ∀ v : domain, field i f (field j g v) = field j g (field i f v)

attribute [instance] System.group System.innerSpace System.complete

lemma contracted {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {D : Submodule ℂ E} (F : Space r →ₗ[ℂ] SpaceTest →ₗ[ℂ] D →ₗ[ℂ] D)
    (i : Index r) (g : Frame) (f : SpaceTest) (v : D) :
    (F ((labels r).onLabel g (component i)) f v : E) =
      ∑ j, coefficient i j g.lin • (F (component ⟨i.1,j⟩) f v : E) := by
  change (F (TensorLabels.transform r g.lin (component i)) f v : E) = _
  rw [TensorLabels.transform_component,Wightman.contract,map_sum]
  simp only [map_smul,LinearMap.sum_apply,LinearMap.smul_apply,Submodule.coe_sum,
    Submodule.coe_smul_of_tower]
  rfl

namespace System
variable (X : System r)

def Ω : X.domain := ⟨X.S.Ω,X.vacuum⟩

def F := extend X.field

theorem basis (i : Index r) : X.F (component i) = X.field i :=
  component_apply X.field i

theorem dense : Dense (X.domain : Set X.E) := by
  apply X.cyclic.mono
  apply Submodule.span_le.mpr
  rintro _ ⟨l,rfl⟩
  exact (polynomial X.field X.Ω l).2

theorem span_induction {p : Space r → Prop} (i : Space r) (basis : ∀ j, p (component j))
    (zero : p 0) (add : ∀ x y, p x → p y → p (x + y))
    (smul : ∀ (c : ℂ) x, p x → p (c • x)) : p i := by
  have hi : i ∈ Submodule.span ℂ (range (component (r := r))) :=
    (TensorLabels.span r).symm ▸ Submodule.mem_top
  refine TensorWightman.span_induction (p := p) hi ?_ zero add smul
  rintro _ ⟨j,rfl⟩
  exact basis j

theorem weak_linear (i : Space r) (u v : X.domain) :
    Continuous (fun f => ⟪(u : X.E),(X.F i f v : X.E)⟫_ℂ) := by
  induction i using span_induction with
  | basis j => rw [X.basis]; exact X.weak j u v
  | zero => simp; exact continuous_const
  | add i j hi hj =>
    simp only [map_add,LinearMap.add_apply,Submodule.coe_add,inner_add_right]
    exact hi.add hj
  | smul c i hi =>
    simp only [map_smul,LinearMap.smul_apply,Submodule.coe_smul_of_tower,inner_smul_right]
    exact continuous_const.mul hi

theorem adjoint_linear (i : Space r) (f : SpaceTest) (u v : X.domain) :
    ⟪(X.F i f u : X.E),(v : X.E)⟫_ℂ =
      ⟪(u : X.E),(X.F (adjoint r i) (Corr.adj f) v : X.E)⟫_ℂ := by
  induction i using span_induction with
  | basis j =>
    rw [TensorLabels.hermitian,X.basis]
    exact X.hermitian j f u v
  | zero => simp
  | add i j hi hj =>
    simp only [map_add,LinearMap.add_apply,Submodule.coe_add,inner_add_right,inner_add_left,hi,hj]
  | smul c i hi =>
    simp only [map_smulₛₗ,RingHom.id_apply,LinearMap.smul_apply,
      Submodule.coe_smul_of_tower,inner_smul_right,inner_smul_left,hi]

theorem covariant (g : Frame) (i : Space r) (f : SpaceTest) (v : X.domain) :
    X.S.U g (X.F i f v : X.E) =
      (X.F ((labels r).onLabel g i) (g.onTest f) ⟨X.S.U g v,X.invariant g v.2⟩ : X.E) := by
  induction i using span_induction with
  | basis j =>
    rw [contracted]
    simp only [X.basis]
    exact X.covariance g j f v
  | zero => simp
  | add i j hi hj =>
    simp only [map_add,LinearMap.add_apply,Submodule.coe_add,hi,hj]
  | smul c i hi =>
    simp only [map_smul,LinearMap.smul_apply,Submodule.coe_smul_of_tower,hi]

theorem local_linear (i j : Space r) (f g : SpaceTest)
    (hf : HasCompactSupport ⇑f) (hg : HasCompactSupport ⇑g) (hs : Separate f g) (v : X.domain) :
    X.F i f (X.F j g v) = X.F j g (X.F i f v) := by
  induction i using span_induction with
  | basis a =>
    induction j using span_induction with
    | basis b => rw [X.basis,X.basis]; exact X.locality a b f g hf hg hs v
    | zero => simp
    | add i j hi hj => simp only [map_add,LinearMap.add_apply,hi,hj]
    | smul c i hi => simp only [map_smul,LinearMap.smul_apply,hi]
  | zero => simp
  | add i j hi hj => simp only [map_add,LinearMap.add_apply,hi,hj]
  | smul c i hi => simp only [map_smul,LinearMap.smul_apply,hi]

theorem tempered (l k : Words (Space r)) (i : Space r) (v : X.domain) :
    Continuous (fun f => ⟪(v : X.E),(Wightman.word X.F X.Ω (l ++ (i,f)::k) : X.E)⟫_ℂ) := by
  induction l generalizing v with
  | nil => exact X.weak_linear i v (Wightman.word X.F X.Ω k)
  | cons a l ih =>
    rcases a with ⟨j,g⟩
    simp only [List.cons_append,Wightman.word]
    have he (w : X.domain) :
        ⟪(v : X.E),(X.F j g w : X.E)⟫_ℂ =
          ⟪(X.F (adjoint r j) (Corr.adj g) v : X.E),(w : X.E)⟫_ℂ := by
      rw [X.adjoint_linear,TensorLabels.involutive,Corr.adj_involutive]
    simp_rw [he]
    exact ih _

def fields : FieldsOn X.S.data (Space r) where
  domain := X.domain
  vacuum := X.vacuum
  field := X.F
  adjointLabel := adjoint r
  cyclic := by
    have hc := X.cyclic
    rw [extend_core] at hc
    exact hc
  tempered := fun l k i => X.tempered l k i X.Ω
  adjoint := X.adjoint_linear
  onLabels := (labels r).onLabel
  onTests := Frame.onTest
  pullback := Frame.pullback
  invariant := X.invariant
  fixes := X.S.fixes
  covariance := X.covariant
  locality := X.local_linear

def model : Model (Space r) where
  Space := X.E
  data := X.S.data
  fields := X.fields

end System
end TensorWightman.QFT.OperatorTheory
