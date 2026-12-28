module

public import TensorWightman.OperatorUniqueness

@[expose] public section

/-!
# Products on the original invariant domain

A scalar weak continuity hypothesis suffices for strong continuity of
products on each vector of the original common domain. In particular
locality extends to spacelike separated Schwartz tests even when their
supports are noncompact.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.OperatorTheory.System
open Profile Reconstruction JointVacuum
open ComponentData (ComponentList)
open Fields (Index)
open Corr (SpaceTest)
open Wightman (Separate)
open Wightman.FieldsOn (truncateTest truncate_limit truncate_support)

variable {Tag : Type} {r : Tag → ℕ} (X : System r) {n : ℕ}

structure Prefix (X : System r) where
  act : X.domain →ₗ[ℂ] X.domain
  star : X.domain →ₗ[ℂ] X.domain
  pair : ∀ x y : X.domain, ⟪(act x : X.E),(y : X.E)⟫_ℂ =
    ⟪(x : X.E),(star y : X.E)⟫_ℂ

def empty : X.Prefix := ⟨LinearMap.id,LinearMap.id,fun _ _ => rfl⟩

namespace Prefix
variable {X}

def push (B : X.Prefix) (i : Index r) (f : SpaceTest) : X.Prefix where
  act := B.act.comp (X.field i f)
  star := (X.field i (Corr.adj f)).comp B.star
  pair _ _ := (B.pair _ _).trans (X.hermitian _ _ _ _)

lemma pair' (B : X.Prefix) (x y : X.domain) :
    ⟪(x : X.E),(B.act y : X.E)⟫_ℂ = ⟪(B.star x : X.E),(y : X.E)⟫_ℂ := by
  rw [← inner_conj_symm,B.pair,inner_conj_symm]

def linear (B : X.Prefix) (i : Index r) (v : X.domain) : SpaceTest →ₗ[ℂ] X.E :=
  X.domain.subtype.comp (B.act.comp ((X.field i).flip v))

theorem continuous (B : X.Prefix) (i : Index r) (v : X.domain) :
    Continuous (fun f => (B.act (X.field i f v) : X.E)) := by
  apply Products.strong X.dense (B.linear i v)
  intro w
  change Continuous (fun f => ⟪(w : X.E),(B.act (X.field i f v) : X.E)⟫_ℂ)
  simp_rw [B.pair']
  exact X.weak i _ _

end Prefix

theorem strong (i : Index r) (v : X.domain) : Continuous (fun f => (X.field i f v : X.E)) :=
  X.empty.continuous i v

def letters (v : X.domain) (i : Fin n → Index r) (f : Fin n → SpaceTest) :=
  polynomial X.field v (wordAt i f)

lemma cons (v : X.domain) (i : Fin (n+1) → Index r) (f : Fin (n+1) → SpaceTest) :
    X.letters v i f = X.field (i 0) (f 0) (X.letters v (Fin.tail i) (Fin.tail f)) := by
  rw [letters,wordAt_succ,polynomial]
  rfl

theorem ordered (v : X.domain) (n : ℕ) (B : X.Prefix) (i : Fin n → Index r) :
    Continuous (fun f => (B.act (X.letters v i f) : X.E)) := by
  induction n generalizing B with
  | zero =>
    simp only [letters,wordAt_zero,polynomial]
    exact continuous_const
  | succ n ih =>
    let A (f : SpaceTest) (g : Fin n → SpaceTest) :=
      (B.act (X.field (i 0) f (X.letters v (Fin.tail i) g)) : X.E)
    have c := Products.joint (A := A)
      (fun f g y => by simp only [A,map_add,LinearMap.add_apply,Submodule.coe_add])
      (fun y => B.continuous _ _)
      (fun f => ih (B.push (i 0) f) (Fin.tail i))
    have h : Continuous (fun f : Fin (n+1) → SpaceTest => (f 0,Fin.tail f)) :=
      (continuous_apply _).prodMk (continuous_pi fun _ => continuous_apply _)
    simp only [X.cons]
    exact c.comp h

theorem continuous_product (v : X.domain) (i : Fin n → Index r) :
    Continuous (fun f => (X.letters v i f : X.E)) := X.ordered v n X.empty i

lemma product_limit (i j : Index r) (f g : SpaceTest) (u v : X.domain) :
    Tendsto (fun R => ⟪(X.field i (truncateTest f R)
      (X.field j (truncateTest g R) u) : X.E),(v : X.E)⟫_ℂ)
      atTop (𝓝 ⟪(X.field i f (X.field j g u) : X.E),(v : X.E)⟫_ℂ) := by
  simp_rw [X.hermitian i]
  exact (((X.strong j u).tendsto g).comp (truncate_limit g)).inner
    (((X.strong i v).tendsto (Corr.adj f)).comp
      ((Wightman.System.adj_continuous.tendsto f).comp (truncate_limit f)))

theorem separated (i j : Index r) (f g : SpaceTest) (h : Separate f g) (u : X.domain) :
    X.field i f (X.field j g u) = X.field j g (X.field i f u) := by
  apply Subtype.ext
  apply Products.ext X.dense
  intro v
  conv_lhs => rw [← inner_conj_symm]
  conv_rhs => rw [← inner_conj_symm]
  apply congrArg (starRingEnd ℂ)
  apply tendsto_nhds_unique (X.product_limit i j f g u v)
  apply (X.product_limit j i g f u v).congr'
  filter_upwards with R
  have hs : Separate (truncateTest f R) (truncateTest g R) := fun x hx y hy =>
    h x (truncate_support f R hx) y (truncate_support g R hy)
  have he := (X.locality i j _ _ (Carriers.compact f R) (Carriers.compact g R) hs u).symm
  exact congrArg (fun z : X.domain => ⟪(z : X.E),(v : X.E)⟫_ℂ) he

end TensorWightman.QFT.OperatorTheory.System
