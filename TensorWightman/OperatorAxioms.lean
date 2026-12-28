module

public import TensorWightman.Realization
public import TensorWightman.LocalEquivalence
public import TensorWightman.ClusterTests

@[expose] public section

/-!
# From a field realization to the distributional hypotheses

No tensor basis is needed in this step. Covariance uses the given
label action. Vacuum uniqueness implies clustering for any sequence
escaping uniformly into spacelike separation.
-/

noncomputable section
open MeasureTheory Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.JointVacuum
open Profile Tube Wightman Reconstruction
open Corr (SpaceTest)
open Cluster (Escapes)

variable {L : Type} [AddCommGroup L] [Module ℂ L] {n : ℕ}
    {S : Distributions L} {R : Labels L} {M : Model L}

namespace Model
variable (M) in
lemma frame_move (x : H4) : M.frame (M.data.M.pureTranslation x) = Frame.move x := by
  exact Frame.ext (M.data.M.translationCoordinates x).1 (M.data.M.translationCoordinates x).2

namespace Realizes
variable (h : M.Realizes S R)

lemma compatible (h : M.Realizes S R) : Cluster.Compatible M.fields R where
  labels := h.action
  adjoint := by
    intro a i
    rw [h.adjoint]
    exact h.adjoint_action ⟨a,0⟩ i

include h in
lemma word_covariant : S.words.Covariant R := by
  refine ⟨h.adjoint_action,fun g l => ?_⟩
  rw [← h.word_values,h.compatible.invariant]

include h in
lemma word_local : S.words.Local := by
  intro u v f g hf hg hs l r
  rw [← h.word_values,Original.scalar_at,Original.scalar_at,Original.polynomial_cons,
    Original.polynomial_cons,M.fields.locality u v f g hf hg hs]

include h in
lemma ket_covariance (g : M.data.M.G) (l : Words L) :
    M.data.M.onStates g (M.ket l) = M.ket (R.act (M.frame g) l) :=
  h.compatible.covariance g l

include h in
lemma ket_translation (x : H4) (l : Words L) :
    M.data.M.shift x (M.ket l) = M.ket (shiftWord x l) := by
  have e := h.ket_covariance (M.data.M.pureTranslation x) l
  rwa [M.frame_move,R.act_move] at e

include h in
lemma word_coefficient (l r : Words L) :
    S.words.coefficient l r =
      (fun x => ⟪M.ket l,M.data.M.shift x (M.ket r)⟫_ℂ) := by
  funext x
  rw [h.ket_translation]
  exact (h.cyclic.gram l (shiftWord x r)).symm

include h in
lemma word_spectrum (l r : Words L) :
    Last.Bochner.SpectralZero (S.words.coefficient l r) Last.futureSetᶜ := by
  rw [h.word_coefficient]
  have hl : Last.Law M.data.M (M.ket l) (M.data.J.diagonal (M.ket l)) :=
    M.data.spectralRepresentation _
  apply hl.mixed_zero
  apply (FieldsOn.null_projection M.data Last.future_closed.isOpen_compl.measurableSet _).mpr
  rw [M.data.positiveEnergy]
  rfl

theorem system (h : M.Realizes S R) : Cluster.WordSystem M.data.M h.cyclic where
  translate := h.ket_translation
  locality := h.word_local
  forward l := h.word_spectrum l l

theorem simple : Cluster.WordSystem.Simple M.data.M h.cyclic := M.data.uniqueVacuum

include h in
theorem conditions : Conditions S.words R where
  covariant := h.word_covariant
  locality := h.word_local
  forward l := h.word_spectrum l l
  cluster := h.system.some_iff.mp h.simple

include h in
theorem state_covariance (g : M.data.M.G) (i : Fin n → L) (F : JointTest n) :
    M.data.M.onStates g (M.state i F) =
      M.state (R.onLabel (M.frame g) ∘ i) (act n (M.frame g) F) := by
  have he : (M.data.M.onStates g).comp (M.state i) =
      (M.state (R.onLabel (M.frame g) ∘ i)).comp (act n (M.frame g)) := by
    apply product_ext
    intro f
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
      M.state_product,act_product,M.state_product,h.ket_covariance]
    simp only [Labels.act,wordAt,List.map_ofFn,comp_def]
  exact DFunLike.congr_fun he F

include h in
lemma state_translate (x : H4) (i : Fin n → L) (F : JointTest n) :
    M.data.M.shift x (M.state i F) = M.state i (translate n x F) := by
  have he := h.state_covariance (M.data.M.pureTranslation x) i F
  have ht : R.onLabel (Frame.move x) ∘ i = i := funext fun j => R.onLabel_move x (i j)
  rwa [M.frame_move,ht,act_translate] at he

include h in
lemma state_value (a : PositionPacket L) :
    ⟪M.data.o.Ω,M.state a.labels a.test⟫_ℂ = S.value a :=
  DFunLike.congr_fun (h.vacuum a.labels) a.test

include h in
lemma state_gram (a b : PositionPacket L) :
    ⟪M.state a.labels a.test,M.state b.labels b.test⟫_ℂ =
      spatialPairing S.D S.A a b := by
  let D := Lists.Cut.atLength a.size b.size
  have he := M.fields.system.adjoint_kernel D a.labels b.labels
    (toMomentum _ a.test) (toMomentum _ b.test)
  change _ = ⟪M.data.o.Ω,M.fields.system.positions
    (D.join (M.fields.adjointLabel ∘ a.labels) b.labels) _⟫_ℂ at he
  rw [← cross_momentum,h.adjoint] at he
  exact he.trans (DFunLike.congr_fun (h.vacuum _) _)

include h in
lemma packet_coefficient (a b : PositionPacket L) (x : H4) :
    S.coefficient a b x =
      ⟪M.state a.labels a.test,M.data.M.shift x (M.state b.labels b.test)⟫_ℂ := by
  rw [h.state_translate]
  exact (h.state_gram a (b.move x)).symm

include h in
theorem cluster {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {z : ι → H4}
    (hz : Escapes l z) (a b : PositionPacket L) :
    Tendsto (fun j => S.coefficient a b (z j)) l (𝓝 (conj (S.value a) * S.value b)) := by
  have he : h.cyclic.vacuum.Ω = M.data.o.Ω := rfl
  simp_rw [h.packet_coefficient]
  have ht := h.system.factorization h.simple hz (M.state a.labels a.test) (M.state b.labels b.test)
  rwa [he,← inner_conj_symm _ M.data.o.Ω,h.state_value a,h.state_value b] at ht

include h in
lemma clusters : S.Clusters := ⟨Cluster.ray,h.cluster Cluster.ray_escapes⟩

end Realizes
end Model
end TensorWightman.QFT.JointVacuum
