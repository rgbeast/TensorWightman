module

public import TensorWightman.GramGap
public import TensorWightman.LocalDetermination

@[expose] public section

/-!
# The vacuum row determines the theory

Each component tuple can have its own window. Agreement of the vacuum
rows of two local reflection matrices already determines the full joint
distributions, hence the entire Gram matrices and the cyclic realizations.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT
open Profile Tube Multi JointVacuum EuclideanStates
open ComponentData (Kernels WightmanAxioms sample_sequence embed)
open Fields (Index basis)

variable {Tag : Type} {r : Tag → ℕ} {D B : Kernels r} {n : ℕ}

namespace ComponentData.WightmanAxioms
variable (h : WightmanAxioms D) (k : WightmanAxioms B) (V : Windows (Index r))

lemma vacuum_row (i : Sample V) :
    (h.sampled V).gram (emptySample V) i =
      h.schwinger (basis ∘ i.2.1) (embed i.2.2.val) := by
  rw [h.gram_value,h.sampled_vacuum,h.vacuum_eval (upper _),configuration,h.evaluate_pack]

theorem vacuum_row_iff :
    (∀ i, (h.sampled V).gram (emptySample V) i = (k.sampled V).gram (emptySample V) i) ↔
    @D = @B := by
  constructor
  · intro he
    funext n i
    obtain ⟨x,hx⟩ := (V i).nonempty
    apply h.basis_injective k i ((V i).inside hx)
    filter_upwards [(V i).isOpen.eventually_mem hx] with y hy
    obtain ⟨q,hq⟩ := sample_sequence y
    have hi := chamber_injective ((V i).inside hy)
    have ha := (h.analytic (basis ∘ i) y hi).continuousAt.tendsto.comp hq
    have hb := (k.analytic (basis ∘ i) y hi).continuousAt.tendsto.comp hq
    refine tendsto_nhds_unique (ha.congr' ?_) hb
    filter_upwards [hq.eventually ((V i).isOpen.eventually_mem hy)] with j hj
    have hh := he ⟨n,i,q j,hj⟩
    rw [h.vacuum_row,k.vacuum_row] at hh
    exact hh
  intro he
  subst B
  exact fun _ => rfl

theorem gram_iff : (h.sampled V).gram = (k.sampled V).gram ↔ @D = @B := by
  refine ⟨fun he => (h.vacuum_row_iff k V).mp fun i => by rw [he],fun he => ?_⟩
  subst B
  rfl

theorem local_gram : SameLocal D B ↔ (h.sampled V).gram = (k.sampled V).gram :=
  (h.local_iff k).trans (h.gram_iff k V).symm

end ComponentData.WightmanAxioms

namespace OperatorTheory.System
variable {X Y : System r}

theorem gram_iff_unitary (V : Windows (Index r)) :
    (X.axioms.sampled V).gram = (Y.axioms.sampled V).gram ↔
      ∃! U : X.E ≃ₗᵢ[ℂ] Y.E, X.Intertwines Y U :=
  (X.axioms.gram_iff Y.axioms V).trans equivalent

end OperatorTheory.System
end TensorWightman.QFT
