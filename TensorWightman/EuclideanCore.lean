module

public import TensorWightman.HeatCore
public import TensorWightman.EuclideanWindows

@[expose] public section

/-!
# An unshifted Hamiltonian core in arbitrary Euclidean windows

For each tuple we may choose a different nonempty open set of strictly
ordered positive times. Their rational point vectors form a graph core
for the Hamiltonian. There is no uniform lower bound on the window
sizes and no need to enlarge the set of sample points by shifts.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT
open Profile Tube Multi JointVacuum EuclideanStates
open ComponentData (RationalPoints embed)
open Fields (Index basis)

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L]
    {d : Last.Data E} {W : Wightman.System d L} {Tag : Type} {r : Tag → ℕ}

namespace Wightman.Multiplet
variable (M : Wightman.Multiplet W r)

theorem point_domain (hw : W.Fixed) (i : Fin n → Index r) {x : Points n} (hx : x ∈ chamber n) :
    M.os (pack (basis ∘ i) x) ∈ d.hamiltonian.domain := by
  obtain ⟨s,hs,y,hy,rfl⟩ := previous hx
  rw [M.os_advance hw _ hy hs.le]
  exact d.heat_smooth hs _

lemma step_graph (hw : W.Fixed) (i : Fin n → Index r) (V : Window n)
    {P : Submodule ℂ (E × E)} (hc : IsClosed (P : Set (E × E)))
    (hp : ∀ q : RationalPoints n, embed q ∈ V.region → ∀ z,
      (M.os (pack (basis ∘ i) (embed q)),z) ∈ d.hamiltonian.graph →
      (M.os (pack (basis ∘ i) (embed q)),z) ∈ P)
    {x : Points n} (hx : x ∈ chamber n) {y : E}
    (hy : (d.heat 1 (M.os (pack (basis ∘ i) x)),y) ∈ d.hamiltonian.graph) :
    (d.heat 1 (M.os (pack (basis ∘ i) x)),y) ∈ P := by
  obtain ⟨s,hs,hl,U,hU⟩ := V.inner
  obtain ⟨A,hA,_⟩ := d.heat_rate hs
  let B := (d.heat (s : ℝ)).prod A
  have he (u : Points n) (hu : u ∈ chamber n) :
      M.os (pack (basis ∘ i) u) ∈ P.comap B.toLinearMap := by
    refine M.os_closed hw i U _ (hc.preimage B.continuous) ?_ u hu
    intro q hq
    obtain ⟨p,he⟩ := advance_embed s q
    have hv := hp p (by rw [he]; exact hU _ hq)
    rw [he,M.os_advance hw i (U.inside hq) hs.le] at hv
    exact hv _ (hA _)
  let a := (1 : ℝ) - s
  have ha : 0 ≤ a := sub_nonneg.mpr hl.le
  have hg := he (advance a x) (advance_chamber ha hx)
  rw [M.os_advance hw i hx ha] at hg
  have h1 : (s : ℝ) + a = 1 := add_sub_cancel _ _
  rw [← h1,d.heat_add hs.le ha] at hy ⊢
  rw [d.hamiltonian.mem_graph_snd_inj hy (hA _) rfl]
  exact hg

theorem rational_graph (hs : Submodule.span ℂ (range M.C) = ⊤)
    (V : Windows (Index r)) (y : Sample V → E)
    (hy : ∀ i, (M.os (configuration i),y i) ∈ d.hamiltonian.graph) :
    (Submodule.span ℂ (range fun i => (M.os (configuration i),y i))).topologicalClosure =
      d.hamiltonian.graph := by
  let P := Submodule.span ℂ (range fun i => (M.os (configuration i),y i))
  refine le_antisymm (P.topologicalClosure_minimal (Submodule.span_le.mpr ?_)
    (d.along Last.Data.timeAxis).closed) ?_
  · rintro _ ⟨i,rfl⟩
    exact hy i
  obtain ⟨A,hA,_⟩ := d.heat_rate zero_lt_one
  rw [← d.heat_core (M.rational_total hs V) zero_lt_one (w := fun i => A (M.os (configuration i)))
    (fun _ => hA _)]
  apply Submodule.topologicalClosure_minimal _ _ P.isClosed_topologicalClosure
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨m,i,q,hq⟩,rfl⟩
  refine M.step_graph (M.generators hs).fixed i (V i) P.isClosed_topologicalClosure ?_
    ((V i).inside hq) (hA _)
  intro p hp z hz
  rw [d.hamiltonian.mem_graph_snd_inj hz (hy ⟨m,i,p,hp⟩) rfl]
  exact P.le_topologicalClosure (Submodule.subset_span ⟨⟨m,i,p,hp⟩,rfl⟩)

end Wightman.Multiplet

namespace ComponentData.WightmanAxioms

variable {D : Kernels r} (h : WightmanAxioms D) (V : Windows (Index r))

theorem sampled_domain (i : Sample V) :
    h.osVector (configuration i) ∈ h.reconstruct.data.hamiltonian.domain :=
  h.fields.point_domain (TensorExample.translations h.words) _ ((V i.2.1).inside i.2.2.property)

def energyVector (i : Sample V) :=
  h.reconstruct.data.hamiltonian ⟨h.osVector (configuration i),h.sampled_domain V i⟩

theorem sampled_graph :
    (Submodule.span ℂ (range fun i => (h.osVector (configuration i),h.energyVector V i))).topologicalClosure =
      h.reconstruct.data.hamiltonian.graph :=
  h.fields.rational_graph (TensorLabels.span r) V (h.energyVector V) (fun i =>
    h.reconstruct.data.hamiltonian.mem_graph ⟨h.osVector (configuration i),h.sampled_domain V i⟩)

end ComponentData.WightmanAxioms
end TensorWightman.QFT
