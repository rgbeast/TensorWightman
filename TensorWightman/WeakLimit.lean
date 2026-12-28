module

public import TensorWightman.GapCriterion

@[expose] public section

/-!
# Weak limits with a common positive mass gap

The Hilbert spaces may change with the index. The only convergence
hypothesis concerns values of the joint distributions on fixed tests.
The limiting tempered family is supplied. Neither the cluster property
of the limit nor a uniform cluster rate is assumed. The filter need not
be countably generated.
-/

noncomputable section
open Set Function Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.ComponentData
open Profile Tube Reconstruction JointVacuum
open Fields (Index)
open TensorLabels (Space)

variable {Tag : Type} {r : Tag → ℕ} {D : Kernels r} {b : ℝ}
    {I : Type*} {A : I → Kernels r} {L : Filter I}

def WeakLimit (A : I → Kernels r) (L : Filter I) (D : Kernels r) : Prop :=
  ∀ {n : ℕ} (i : Fin n → Index r) (F : JointTest n), Tendsto (fun t => A t i F) L (𝓝 (D i F))

def MassBound (D : Kernels r) (b : ℝ) : Prop :=
  ∃ M : Model (Space r), Represents D M ∧ M.data.J.projection (Last.massBand b) = 0

lemma MassBound.axioms (h : MassBound D b) : WightmanAxioms D := by
  obtain ⟨_,m,_⟩ := h
  exact m.axioms

lemma MassBound.in_model (h : MassBound D b) (hb : 0 < b)
    {M : Model (Space r)} (m : Represents D M) :
    M.data.J.projection (Last.massBand b) = 0 :=
  (M.data.mass_gap_iff hb).mpr (m.isolation_iff.mp ((gapped_iff hb).mpr h).2)

namespace WeakLimit
variable (h : WeakLimit A L D)
include h

theorem packets (p : TestPacket r) :
    Tendsto (fun t => packetEval (A t) p) L (𝓝 (packetEval D p)) := h _ _

theorem lists (p : ComponentList r) :
    Tendsto (fun t => read (A t) p) L (𝓝 (read D p)) := h.packets (elementaryPacket p)

theorem pairs (p q : TestPacket r) :
    Tendsto (fun t => ordered (A t) p q) L (𝓝 (ordered D p q)) :=
  h.packets (concatenate p q)

variable [L.NeBot]

theorem positivity (ha : ∀ᶠ t in L, Kinematics (A t)) :
    MatrixPositive (fun p q => ordered D (packetStar p) q) := by
  intro α s a c
  let value (B : Kernels r) := ∑ i ∈ s, ∑ j ∈ s,
    conj (c i) * c j * ordered B (packetStar (a i)) (a j)
  have ht : Tendsto (fun t => value (A t)) L (𝓝 (value D)) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      Tendsto.const_mul _ (h.pairs (packetStar (a i)) (a j))
  have hz : Nonnegative (value D) := by
    apply nonnegative_closed.mem_of_tendsto ht
    filter_upwards [ha] with t he
    obtain ⟨u,hu,hu'⟩ := he.positivity s a c
    change Nonnegative (value (A t))
    rw [show value (A t) = (u : ℂ) from hu',Nonnegative,Complex.ofReal_re,Complex.ofReal_im]
    exact ⟨hu,rfl⟩
  exact ⟨(value D).re,hz.1,Complex.ext rfl hz.2⟩

theorem kinematics (ha : ∀ᶠ t in L, Kinematics (A t)) : Kinematics D := by
  refine ⟨?_,h.positivity ha,?_,?_,?_⟩
  · intro i
    exact tendsto_nhds_unique (h i _) (tendsto_const_nhds.congr'
      (ha.mono fun _ hc => (hc.normalized i).symm))
  · intro n g i F
    refine tendsto_nhds_unique (f := fun t => A t i F) ?_ (h i F)
    exact (tendsto_finsetSum _ fun j _ => Tendsto.const_mul _
      (h (reindex i j) (act n g F))).congr' (ha.mono fun _ hc => hc.covariance g i F)
  · intro n i k F hf hs
    exact tendsto_nhds_unique (h i F) ((h (i ∘ adjacent k) (permute (adjacent k) F)).congr'
      (ha.mono fun _ hc => (hc.locality i k F hf hs).symm))
  · intro n i F hf hs
    exact tendsto_nhds_unique (h i (toPosition n F)) (tendsto_const_nhds.congr'
      (ha.mono fun _ hc => (hc.spectrum i F hf hs).symm))

theorem isolation (ha : ∀ᶠ t in L, Isolation (A t) b) : Isolation D b := by
  intro p f hf hs
  have ht := h.lists (Testing.unpack p)
  exact tendsto_nhds_unique (h.packets (cutoff _ _ f))
    ((((Complex.continuous_conj.tendsto _).comp ht).mul ht).const_mul (f 0) |>.congr'
      (ha.mono fun _ hc => (hc p f hf hs).symm))

theorem mass_bound (hb : 0 < b) (ha : ∀ᶠ t in L, MassBound (A t) b) : MassBound D b := by
  have he := ha.mono fun _ hx => (gapped_iff hb).mpr hx
  exact (gapped_iff hb).mp ⟨h.kinematics (he.mono fun _ hx => hx.1),
    h.isolation (he.mono fun _ hx => hx.2)⟩

theorem reconstruction (hb : 0 < b) (ha : ∀ᶠ t in L, MassBound (A t) b) :
    WightmanAxioms D ∧ MassBound D b ∧
      ∀ M : Model (Space r), Represents D M →
        M.data.J.projection {p | p ≠ 0 ∧ Last.square p < b^2} = 0 := by
  have he := h.mass_bound hb ha
  exact ⟨he.axioms,he,fun _ m => he.in_model hb m⟩

theorem exclusion {S : Set H4} (hs : IsOpen S)
    (ha : ∀ᶠ t in L, ∃ M : Model (Space r), Represents (A t) M ∧ M.data.J.projection S = 0)
    {M : Model (Space r)} (m : Represents D M) : M.data.J.projection S = 0 := by
  apply (m.projection_iff hs).mpr
  intro l f hf ht
  rw [← cutoff_eval]
  refine tendsto_nhds_unique (h.packets (cutoff l l f)) (tendsto_const_nhds.congr' ?_)
  filter_upwards [ha] with t ⟨N,k,hz⟩
  rw [cutoff_eval]
  exact ((k.projection_iff hs).mp hz l f hf ht).symm

end WeakLimit
end TensorWightman.QFT.ComponentData
