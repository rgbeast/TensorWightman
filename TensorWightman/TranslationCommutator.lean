module

public import TensorWightman.TranslationCores

@[expose] public section

/-!
# Infinitesimal translation covariance

A joint packet transforms by differentiating its test in the common
spacetime direction. On the packet domain the commutator with a
generator equals the corresponding differentiated packet, with the
factor dictated by the convention U'(0) = i H.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT
open Profile Tube Reconstruction JointVacuum
open ComponentData (ComponentList TestPacket concatenate packetRate)
open Fields (Index)
open Corr (SpaceTest)

namespace JointVacuum
variable {n m : ℕ}

theorem tensor_rate (v : H4) (F : JointTest n) (G : JointTest m) :
    rate (fun _ => v) (tensor F G) =
      tensor (rate (fun _ => v) F) G + tensor F (rate (fun _ => v) G) := by
  apply SchwartzMap.ext
  intro x
  let a := x ∘ Fin.castAdd m
  let b := x ∘ Fin.natAdd n
  have hd := shift_rate (tensor F G) (fun _ => v) x 0
  have he := (shift_rate F (fun _ => v) a 0).mul (shift_rate G (fun _ => v) b 0)
  have ht (t : ℝ) : translateTest (t • (fun _ => v)) (tensor F G) x =
      translateTest (t • (fun _ => v)) F a * translateTest (t • (fun _ => v)) G b := by
    rw [translateTest_apply,tensor_apply]
    rfl
  simp_rw [ht] at hd
  have hu := hd.unique he
  simpa only [zero_smul,translateTest_apply,sub_zero,add_apply,tensor_apply,a,b]
    using hu

end JointVacuum

namespace OperatorTheory.System
variable {Tag : Type} {r : Tag → ℕ} (X : System r)

theorem rate_product (v : H4) (a b : TestPacket r) :
    X.state (packetRate v (concatenate a b)) =
      X.state (concatenate (packetRate v a) b) + X.state (concatenate a (packetRate v b)) := by
  apply Subtype.ext
  simp only [state,packet,packetRate,concatenate,Submodule.coe_add,tensor_rate]
  exact map_add (X.joint X.Ω (Fin.append a.labels b.labels)) _ _

theorem commutator (v : H4) (a : TestPacket r) (x : X.borchers) :
    X.differentiated v (X.act a x) - X.act a (X.differentiated v x) =
      (-Complex.I) • X.act (packetRate v a) x := by
  induction x using X.state_induction with
  | basis b =>
    rw [X.act_state,X.differentiated_state,X.differentiated_state,map_smul,X.act_state,
      X.act_state,X.rate_product,smul_add,add_sub_cancel_right]
  | zero => simp
  | add x y hx hy =>
    simp only [map_add,smul_add]
    rw [add_sub_add_comm,hx,hy]
  | smul c x hx =>
    simp only [map_smul,← smul_sub,hx,smul_comm c (-Complex.I)]

theorem differentiated_pair (v : H4) (x y : X.borchers) :
    ⟪(X.differentiated v x : X.E),(y : X.E)⟫_ℂ =
      ⟪(x : X.E),(X.differentiated v y : X.E)⟫_ℂ :=
  (X.S.data.along v).symmetric ⟨x,X.in_generator v x.2⟩ ⟨y,X.in_generator v y.2⟩

theorem differentiated_move (v a : H4) (x : X.borchers) :
    X.differentiated v (X.transport (Frame.move a) x) =
      X.transport (Frame.move a) (X.differentiated v x) := by
  apply Subtype.ext
  apply (X.S.data.generator v).mem_graph_snd_inj
    (X.differentiated_graph v (X.transport (Frame.move a) x)) _ rfl
  rw [X.S.data.generator_graph]
  have hd := (X.S.data.generator_graph v _ _).mp (X.differentiated_graph v x)
  have he := ((X.S.data.M.shift a).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hd
  change HasDerivAt (fun t : ℝ => X.S.data.M.shift a (X.S.data.M.shift (t • v) x))
    (X.S.data.M.shift a (Complex.I • (X.differentiated v x : X.E))) 0 at he
  change HasDerivAt (fun t : ℝ => X.S.data.M.shift (t • v) (X.S.data.M.shift a x))
    (Complex.I • X.S.data.M.shift a (X.differentiated v x)) 0
  simp_rw [← X.S.data.M.shift_add,add_comm a,map_smul] at he
  simp_rw [← X.S.data.M.shift_add]
  exact he

theorem commute (v w : H4) (x : X.borchers) :
    X.differentiated v (X.differentiated w x) = X.differentiated w (X.differentiated v x) := by
  apply Subtype.ext
  apply Products.ext X.borchers_dense
  intro y
  have he (t : ℝ) :
      ⟪(y : X.E),X.S.data.M.shift (t • v) (X.differentiated w x)⟫_ℂ =
        ⟪(X.differentiated w y : X.E),X.S.data.M.shift (t • v) x⟫_ℂ := by
    change ⟪(y : X.E),(X.transport (Frame.move (t • v)) (X.differentiated w x) : X.E)⟫_ℂ =
      ⟪(X.differentiated w y : X.E),(X.transport (Frame.move (t • v)) x : X.E)⟫_ℂ
    rw [← X.differentiated_move,X.differentiated_pair]
  have rate (a b : X.borchers) : HasDerivAt (fun t : ℝ =>
      ⟪(a : X.E),X.S.data.M.shift (t • v) b⟫_ℂ)
      (Complex.I * ⟪(a : X.E),(X.differentiated v b : X.E)⟫_ℂ) 0 := by
    rw [← inner_smul_right]
    exact ((innerSL ℂ (a : X.E)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
      ((X.S.data.generator_graph _ _ _).mp (X.differentiated_graph v b))
  have hu := rate y (X.differentiated w x)
  simp_rw [he] at hu
  rw [← X.differentiated_pair w]
  exact mul_left_cancel₀ Complex.I_ne_zero (hu.unique (rate (X.differentiated w y) x))

end OperatorTheory.System
end TensorWightman.QFT
