module

public import TensorWightman.BorchersAction

@[expose] public section

/-!
# Covariance of joint test operators

The tensor transformation law holds on the full original domain, with
one matrix contraction per insertion. It implies invariance of the
domain spanned by general packets.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.OperatorTheory.System
open Profile Tube Reconstruction JointVacuum
open ComponentData (ComponentList TestPacket Indices reindex Slots)
open Fields (Index)
open TensorLabels (Space component coefficient labels)
open Corr (SpaceTest)

variable {Tag : Type} {r : Tag → ℕ} (X : System r) {n : ℕ}

def move (g : Frame) : X.domain →ₗ[ℂ] X.domain :=
  (((X.S.U g).toLinearMap).comp X.domain.subtype).codRestrict X.domain (fun x => X.invariant g x.2)

lemma move_apply (g : Frame) (v : X.domain) : (X.move g v : X.E) = X.S.U g v := rfl

lemma move_vacuum (g : Frame) : X.move g X.Ω = X.Ω := Subtype.ext (X.S.fixes _)

def labelled (x : X.domain) (u : Fin n → Space r) (f : Fin n → SpaceTest) :=
  Wightman.word X.F x (wordAt u f)

lemma labelled_cons (x : X.domain) (u : Fin (n+1) → Space r) (f : Fin (n+1) → SpaceTest) :
    X.labelled x u f = X.F (u 0) (f 0) (X.labelled x (Fin.tail u) (Fin.tail f)) := by
  rw [labelled,wordAt_succ,Wightman.word]
  rfl

lemma labelled_basis (x : X.domain) (i : Fin n → Index r) (f : Fin n → SpaceTest) :
    X.labelled x (component ∘ i) f = X.letters x i f := by
  rw [labelled,← lift_at]
  exact extend_polynomial x X.field _

lemma labelled_slots (x : X.domain) (f : Fin n → SpaceTest) :
    Slots (RingHom.id ℂ) (fun u => X.labelled x u f) := by
  induction n with
  | zero => exact fun _ k => Fin.elim0 k
  | succ n ih =>
    intro u k
    refine Fin.cases ?_ (fun j => ?_) k
    · refine ⟨((X.F.flip (f 0)).flip (X.labelled x (Fin.tail u) (Fin.tail f))),?_⟩
      intro v
      dsimp only
      rw [X.labelled_cons,update_self,Fin.tail_update_zero]
      rfl
    · obtain ⟨T,h⟩ := ih (Fin.tail f) (Fin.tail u) j
      refine ⟨(X.F (u 0) (f 0)).comp T,fun v => ?_⟩
      dsimp only at h ⊢
      rw [X.labelled_cons,Fin.tail_update_succ,update_of_ne (Ne.symm j.succ_ne_zero),h]
      rfl

lemma labelled_move (x : X.domain) (g : Frame) (u : Fin n → Space r)
    (f : Fin n → SpaceTest) :
    X.move g (X.labelled x u f) =
      X.labelled (X.move g x) ((labels r).onLabel g ∘ u) (g.onTest ∘ f) := by
  induction n with
  | zero => simp only [labelled,wordAt_zero,Wightman.word]
  | succ n ih =>
    rw [X.labelled_cons,X.labelled_cons]
    apply Subtype.ext
    rw [X.move_apply,X.covariant]
    change (X.F _ _ (X.move g (X.labelled x (Fin.tail u) (Fin.tail f))) : X.E) = _
    rw [ih]
    rfl

theorem letters_move (x : X.domain) (g : Frame) (i : Fin n → Index r) (f : Fin n → SpaceTest) :
    X.S.U g (X.letters x i f) = ∑ b : Indices i,
      (∏ k, coefficient (i k) (b k) g.lin) •
        (X.letters (X.move g x) (reindex i b) (g.onTest ∘ f) : X.E) := by
  let B := fun a : Fin n → Index r => X.letters (X.move g x) a (g.onTest ∘ f)
  let T := ComponentData.extend B
  have hl := (X.labelled_slots (X.move g x) (g.onTest ∘ f)).ext
    (ComponentData.multilinear_slots T) (fun a => (X.labelled_basis _ a _).trans
      (ComponentData.extend_component B a).symm)
  let v (k : Fin n) (b : Fin (r (i k).1) → Fin 4) :=
    coefficient (i k) b g.lin • component (r := r) ⟨(i k).1,b⟩
  have hv : (labels r).onLabel g ∘ (component ∘ i) = fun k => ∑ b, v k b :=
    funext fun k => TensorLabels.transform_component g.lin (i k)
  rw [← X.move_apply,← X.labelled_basis,X.labelled_move,hl,hv,T.map_sum v,Submodule.coe_sum]
  apply Finset.sum_congr rfl
  intro b _
  let c := fun k => coefficient (i k) (b k) g.lin
  change (T (fun k => c k • (component ∘ reindex i b) k) : X.E) = _
  rw [T.map_smul_univ,Submodule.coe_smul_of_tower]
  exact congrArg (fun y : X.domain => (∏ k, c k) • (y : X.E))
    (ComponentData.extend_component B (reindex i b))

theorem joint_covariance (x : X.domain) (g : Frame) (i : Fin n → Index r) (F : JointTest n) :
    X.S.U g (X.joint x i F) = ∑ b : Indices i,
      (∏ k, coefficient (i k) (b k) g.lin) •
        X.joint (X.move g x) (reindex i b) (JointVacuum.act n g F) := by
  have he : (X.S.U g).comp (X.joint x i) = ∑ b : Indices i,
      (∏ k, coefficient (i k) (b k) g.lin) •
        (X.joint (X.move g x) (reindex i b)).comp (JointVacuum.act n g) := by
    apply product_ext
    intro f
    simp only [ContinuousLinearMap.comp_apply,sum_apply,
      smul_apply,act_product,X.joint_product,X.letters_move]
  have hf := DFunLike.congr_fun he F
  simpa only [ContinuousLinearMap.comp_apply,sum_apply,
    smul_apply] using hf

theorem packet_covariance (a : TestPacket r) (g : Frame) :
    X.S.U g (X.packet a) = ∑ b : Indices a.labels,
      (∏ k, coefficient (a.labels k) (b k) g.lin) •
        X.packet ⟨a.size,reindex a.labels b,JointVacuum.act a.size g a.test⟩ := by
  simp only [packet,X.joint_covariance,X.move_vacuum]

theorem borchers_invariant (g : Frame) : MapsTo (X.S.U g) (X.borchers : Set X.E) X.borchers := by
  intro x hx
  refine TensorWightman.span_induction (p := fun x => X.S.U g x ∈ X.borchers)
    hx ?_ ?_ ?_ ?_
  · rintro _ ⟨a,rfl⟩
    rw [X.packet_covariance]
    exact X.borchers.sum_mem fun _ _ => X.borchers.smul_mem _ (X.packet_mem _)
  · rw [map_zero]
    exact X.borchers.zero_mem
  · intro x y hx hy
    rw [map_add]
    exact X.borchers.add_mem hx hy
  · intro c x hx
    rw [map_smul]
    exact X.borchers.smul_mem c hx

end TensorWightman.QFT.OperatorTheory.System
