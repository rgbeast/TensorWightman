module

public import TensorWightman.TranslationCommutator

@[expose] public section

/-!
# Translation generators on the original polynomials

The generator acts by the Leibniz rule on ordinary smeared fields.
For U'(0) = i P the commutator is i times the field smeared with
the directional derivative of the test. The algebraic polynomial
core is stable under every generator.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT
open Profile Tube Reconstruction JointVacuum
open ComponentData (ComponentList TestPacket elementaryPacket packetRate)
open Fields (Index)
open Corr (SpaceTest)

variable {Tag : Type} {r : Tag → ℕ}

def directional (v : H4) : SpaceTest →L[ℂ] SpaceTest := LineDeriv.lineDerivOpCLM ℂ SpaceTest v

theorem directional_translate (f : SpaceTest) (x v : H4) :
    HasDerivAt (fun t : ℝ => f (x - t • v)) (-(directional v f x)) 0 := by
  have ht := (((hasDerivAt_id' (0:ℝ)).smul_const v).neg.const_add x)
  simp only [one_smul] at ht
  have hd := (f.differentiable (x - (0:ℝ) • v)).hasFDerivAt.comp_hasDerivAt 0 ht
  simp only [comp_def,zero_smul,sub_zero,map_neg] at hd
  exact hd

namespace OperatorTheory.System
variable (X : System r)

lemma single_value (f : SpaceTest) (x : Positions 1) : singleTest f x = f (x 0) := by
  rw [singleTest,single_exists.choose_spec,product_apply,Fin.prod_univ_one]

lemma rate_single (v : H4) (f : SpaceTest) :
    rate (fun _ => v) (singleTest f) = singleTest (-directional v f) := by
  apply SchwartzMap.ext
  intro x
  have ht := shift_rate (singleTest f) (fun _ => v) x 0
  simp only [translateTest_apply,single_value,Pi.sub_apply,Pi.smul_apply,zero_smul,sub_zero] at ht
  rw [single_value]
  exact ht.unique (directional_translate f (x 0) v)

lemma rate_letter (v : H4) (i : Index r) (f : SpaceTest) :
    packetRate v (elementaryPacket [(i,f)]) = elementaryPacket [(i,-directional v f)] := by
  rw [single_packet,single_packet,packetRate]
  simp only [rate_single]

theorem field_commutator (v : H4) (i : Index r) (f : SpaceTest) (x : X.borchers) :
    X.differentiated v (X.packetFields i f x) - X.packetFields i f (X.differentiated v x) =
      Complex.I • X.packetFields i (directional v f) x := by
  rw [X.packetFields_apply,X.commutator,rate_letter,← X.packetFields_apply,map_neg,
    LinearMap.neg_apply,neg_smul,smul_neg,neg_neg]

lemma derivative_vacuum (v : H4) : X.differentiated v X.ground = 0 :=
  Subtype.ext ((X.S.data.generator v).mem_graph_snd_inj
    (X.differentiated_graph v X.ground) (X.S.data.generator_vacuum v) rfl)

lemma polynomial_invariant (i : Index r) (f : SpaceTest) (x : X.borchers)
    (hx : (x : X.E) ∈ X.core) : (X.packetFields i f x : X.E) ∈ X.core := by
  let T := X.packetFields i f
  have he : ∀ u ∈ X.core, ∀ y : X.borchers, (y : X.E) = u → (T y : X.E) ∈ X.core := by
    intro u hu
    have hw : ∃ z : X.borchers, (z : X.E) = u ∧ (T z : X.E) ∈ X.core := by
      refine TensorWightman.span_induction (p := fun w => ∃ z : X.borchers,
        (z : X.E) = w ∧ (T z : X.E) ∈ X.core) hu ?_ ?_ ?_ ?_
      · rintro _ ⟨l,rfl⟩
        refine ⟨X.basisVector l,rfl,?_⟩
        rw [show T = X.packetFields i f from rfl,X.packetFields_basis]
        exact X.ket_mem _
      · exact ⟨0,rfl,by simp⟩
      · rintro _ _ ⟨y,rfl,hy⟩ ⟨z,rfl,hz⟩
        exact ⟨y+z,rfl,by rw [map_add]; exact X.core.add_mem hy hz⟩
      · rintro c _ ⟨z,rfl,hz⟩
        exact ⟨c • z,rfl,by rw [map_smul]; exact X.core.smul_mem c hz⟩
    obtain ⟨z,hz,ht⟩ := hw
    intro y hy
    rw [show y = z from Subtype.ext (hy.trans hz.symm)]
    exact ht
  exact he _ hx x rfl

lemma differentiated_word (v : H4) (l : ComponentList r) :
    (X.differentiated v (X.basisVector l) : X.E) ∈ X.core := by
  induction l with
  | nil =>
    change (X.differentiated v X.ground : X.E) ∈ _
    rw [X.derivative_vacuum]
    exact X.core.zero_mem
  | cons a l ih =>
    obtain ⟨i,f⟩ := a
    rw [← X.packetFields_basis,sub_eq_iff_eq_add.mp (X.field_commutator v i f _)]
    rw [X.packetFields_basis]
    exact X.core.add_mem (X.core.smul_mem _ (X.ket_mem _)) (X.polynomial_invariant _ _ _ ih)

theorem polynomial_stable (v : H4) {x : X.E} (hx : x ∈ X.core) :
    ∃ y ∈ X.core, (x,y) ∈ (X.S.data.generator v).graph := by
  let P := (X.S.data.generator v).graph
  refine TensorWightman.span_induction (p := fun x => ∃ y ∈ X.core, (x,y) ∈ P)
    hx ?_ ⟨0,X.core.zero_mem,P.zero_mem⟩ ?_ ?_
  · rintro _ ⟨l,rfl⟩
    exact ⟨_,X.differentiated_word v l,X.differentiated_graph v (X.basisVector l)⟩
  · rintro _ _ ⟨y,hy,hy'⟩ ⟨z,hz,hz'⟩
    exact ⟨y+z,X.core.add_mem hy hz,P.add_mem hy' hz'⟩
  · rintro c _ ⟨y,hy,hy'⟩
    exact ⟨c • y,X.core.smul_mem c hy,P.smul_mem c hy'⟩

end OperatorTheory.System
end TensorWightman.QFT
