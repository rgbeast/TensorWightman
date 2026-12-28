module

public import TensorWightman.Adjointable

@[expose] public section

/-!
# Component fields on the packet domain

The packet domain itself satisfies the original operator axioms.
The extension has the same polynomial vectors as the input system.
No equality with an arbitrarily chosen larger domain is needed.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.OperatorTheory.System
open Profile Tube Reconstruction JointVacuum
open ComponentData (ComponentList TestPacket packetStar elementaryPacket Indices reindex Kernels)
open Fields (Index)
open TensorLabels (coefficient)
open Corr (SpaceTest)
open Wightman (Separate)

variable {Tag : Type} {r : Tag → ℕ} (X : System r) {n : ℕ}

theorem core_move (g : Frame) {x : X.E} (hx : x ∈ X.core) : X.S.U g x ∈ X.core := by
  rw [X.core_eq] at hx ⊢
  exact X.fields.core_invariant g hx

lemma single_exists :
    ∃ T : SpaceTest →L[ℂ] JointTest 1, ∀ f, T f = product (fun _ : Fin 1 => f) := by
  obtain ⟨T,ht⟩ := elementary_slot (0 : Fin 1 → SpaceTest) 0
  refine ⟨(toPosition 1).toContinuousLinearMap.comp T,fun f => ?_⟩
  have he : update (0 : Fin 1 → SpaceTest) 0 f = fun _ => f := by
    funext k
    rw [Subsingleton.elim k 0,update_self]
  change toPosition 1 (T f) = _
  rw [← ht,he,position_elementary]

def singleTest : SpaceTest →L[ℂ] JointTest 1 := single_exists.choose

lemma single_packet (i : Index r) (f : SpaceTest) :
    elementaryPacket [(i,f)] = ⟨1,fun _ => i,singleTest f⟩ := by
  rw [singleTest,single_exists.choose_spec]
  have he : wordAt (fun _ : Fin 1 => i) (fun _ => f) = [(i,f)] := by
    simp [wordAt,List.ofFn_succ]
  rw [← he,ComponentData.elementary_word]

def packetFields : Operators r X.borchers := fun i =>
  (X.act_linear (fun _ : Fin 1 => i)).exists.choose.comp singleTest.toLinearMap

lemma packetFields_apply (i : Index r) (f : SpaceTest) :
    X.packetFields i f = X.act (elementaryPacket [(i,f)]) := by
  rw [single_packet]
  exact (X.act_linear _).exists.choose_spec _

lemma packetFields_adjointable (i : Index r) (f : SpaceTest) :
    Adjointable (X.packetFields i f) := by
  rw [X.packetFields_apply]
  exact X.act_adjointable _

theorem packetFields_strong (i : Index r) (v : X.borchers) :
    Continuous (fun f => (X.packetFields i f v : X.E)) := by
  simp_rw [X.packetFields_apply,single_packet,← X.jointAction_apply]
  exact (X.jointAction _ _).continuous.comp singleTest.continuous

theorem packetFields_pair (i : Index r) (f : SpaceTest) (x y : X.borchers) :
    ⟪(X.packetFields i f x : X.E),(y : X.E)⟫_ℂ =
      ⟪(x : X.E),(X.packetFields i (Corr.adj f) y : X.E)⟫_ℂ := by
  rw [X.packetFields_apply,X.packetFields_apply,X.act_pair,ComponentData.elementary_star]
  rfl

lemma packetFields_original (i : Index r) (f : SpaceTest) (x : X.borchers) (y : X.domain)
    (hx : (x : X.E) ∈ X.core) (he : (x : X.E) = y) :
    (X.packetFields i f x : X.E) = (X.field i f y : X.E) := by
  rw [X.packetFields_apply,X.act_original _ _ y hx he,elementaryPacket,X.joint_product,
    letters,ComponentData.elementary_at,polynomial,polynomial]

lemma packetFields_basis (i : Index r) (f : SpaceTest) (l : ComponentList r) :
    X.packetFields i f (X.basisVector l) = X.basisVector ((i,f)::l) := by
  rw [X.packetFields_apply,X.act_elementary]
  rfl

theorem packetFields_local (i j : Index r) (f g : SpaceTest) (hs : Separate f g)
    (v : X.borchers) :
    X.packetFields i f (X.packetFields j g v) = X.packetFields j g (X.packetFields i f v) := by
  have he : (X.packetFields i f).comp (X.packetFields j g) =
      (X.packetFields j g).comp (X.packetFields i f) := by
    apply X.test_on_words
      ((X.packetFields_adjointable i f).comp (X.packetFields_adjointable j g))
      ((X.packetFields_adjointable j g).comp (X.packetFields_adjointable i f))
    intro l
    simp only [LinearMap.comp_apply,X.packetFields_basis]
    apply Subtype.ext
    exact congrArg (fun z : X.domain => (z : X.E)) (X.separated i j f g hs (polynomial X.field X.Ω l))
  exact DFunLike.congr_fun he v

theorem packetFields_covariance (g : Frame) (i : Index r) (f : SpaceTest)
    (x : X.borchers) :
    X.S.U g (X.packetFields i f x) = ∑ j, coefficient i j g.lin •
      (X.packetFields ⟨i.1,j⟩ (g.onTest f) (X.transport g x) : X.E) := by
  have he : (X.transport g).comp (X.packetFields i f) =
      ∑ j, coefficient i j g.lin •
        (X.packetFields ⟨i.1,j⟩ (g.onTest f)).comp (X.transport g) := by
    refine X.test_on_words
      ((X.transport_adjointable g).comp (X.packetFields_adjointable i f))
      (Adjointable.sum (fun _ => Adjointable.smul
        ((X.packetFields_adjointable _ _).comp (X.transport_adjointable g)) _)) ?_
    intro l
    apply Subtype.ext
    let v := polynomial X.field X.Ω l
    simp only [LinearMap.comp_apply,X.transport_apply,LinearMap.sum_apply,LinearMap.smul_apply,
      Submodule.coe_sum,Submodule.coe_smul_of_tower]
    rw [X.packetFields_original i f _ v (X.ket_mem l) rfl,X.covariance]
    exact Finset.sum_congr rfl fun j _ => congrArg (coefficient i j g.lin • ·)
      (X.packetFields_original _ _ _ (X.move g v) (X.core_move _ (X.ket_mem l)) rfl).symm
  have hx := congrArg (fun z : X.borchers => (z : X.E)) (DFunLike.congr_fun he x)
  simpa only [LinearMap.comp_apply,LinearMap.sum_apply,LinearMap.smul_apply,X.transport_apply,
    Submodule.coe_sum,Submodule.coe_smul_of_tower] using hx

lemma packet_polynomial (l : ComponentList r) :
    polynomial X.packetFields X.ground l = X.basisVector l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨i,f⟩ := a
    rw [polynomial,ih,X.packetFields_basis]

def onPackets : System r where
  E := X.E
  S := X.S
  domain := X.borchers
  vacuum := X.vacuum_borchers
  field := X.packetFields
  cyclic := by
    change Dense (Submodule.span ℂ (range fun l =>
      (polynomial X.packetFields X.ground l : X.E)) : Set X.E)
    simp_rw [X.packet_polynomial]
    exact X.basis_total
  weak i u v := continuous_const.inner (X.packetFields_strong i v)
  hermitian := X.packetFields_pair
  invariant := X.borchers_invariant
  covariance := X.packetFields_covariance
  locality i j f g _ _ hs := X.packetFields_local i j f g hs

lemma onPackets_ket (l : ComponentList r) : X.onPackets.ket l = X.ket l :=
  congrArg Subtype.val (X.packet_polynomial l)

theorem onPackets_matches {D : Kernels r} (h : X.Matches D) : X.onPackets.Matches D := by
  constructor
  intro n i f
  rw [expectation,X.onPackets_ket]
  exact h.products i f

end TensorWightman.QFT.OperatorTheory.System
