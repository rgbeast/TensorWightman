module

public import TensorWightman.HeatRegularity
public import TensorWightman.ReehSchlieder

@[expose] public section

/-!
# Hamiltonian cores after a fixed positive time step

The heat image of any total family has graph-dense linear span. One
step suffices, even when the times available in the family stay away
from zero. No basis, eigenvectors or discreteness assumption is used.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.Last.Data
open Profile

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (d : Data E) {s : ℝ} {I : Type}

theorem heat_total (s : ℝ) : Total (d.heat s) := by
  apply Reeh.total_of_inner
  intro u hu
  have he : d.heat s u = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    rw [d.heat_symmetric]
    exact hu _
  exact d.heat_injective s (he.trans (map_zero _).symm)

lemma closed_smoothing {v : I → E} (ht : Total v) (hs : 0 < s)
    {P : Submodule ℂ (E × E)} (hc : IsClosed (P : Set (E × E)))
    (hp : ∀ i z, (d.heat s (v i),z) ∈ d.hamiltonian.graph → (d.heat s (v i),z) ∈ P) :
    ∀ u z, (d.heat s u,z) ∈ d.hamiltonian.graph → (d.heat s u,z) ∈ P := by
  obtain ⟨A,hA,_⟩ := d.heat_rate hs
  let B := (d.heat s).prod A
  have he : Submodule.span ℂ (range v) ≤ P.comap B.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hp i _ (hA _)
  intro u z hz
  rw [d.hamiltonian.mem_graph_snd_inj hz (hA u) rfl]
  exact closure_minimal (fun x (hx : x ∈ Submodule.span ℂ (range v)) => he hx)
    (hc.preimage B.continuous) (ht u)

theorem heat_core {v w : I → E} (ht : Total v) (hs : 0 < s)
    (hw : ∀ i, (d.heat s (v i),w i) ∈ d.hamiltonian.graph) :
    (Submodule.span ℂ (range fun i => (d.heat s (v i),w i))).topologicalClosure =
      d.hamiltonian.graph := by
  let P := Submodule.span ℂ (range fun i => (d.heat s (v i),w i))
  have hc := P.isClosed_topologicalClosure
  refine le_antisymm (P.topologicalClosure_minimal (Submodule.span_le.mpr ?_)
    (d.along timeAxis).closed) ?_
  · rintro _ ⟨i,rfl⟩
    exact hw i
  have he (u z : E) (hz : (d.heat s u,z) ∈ d.hamiltonian.graph) :
      (d.heat s u,z) ∈ P.topologicalClosure := by
    refine d.closed_smoothing ht hs hc ?_ u z hz
    intro i y hy
    rw [d.hamiltonian.mem_graph_snd_inj hy (hw i) rfl]
    exact P.le_topologicalClosure (Submodule.subset_span ⟨i,rfl⟩)
  rintro ⟨x,y⟩ hxy
  have hmem (t : ℝ) (ht' : 0 < t) : (d.heat t x,d.heat t y) ∈ P.topologicalClosure := by
    refine d.closed_smoothing (d.heat_total s) ht' hc ?_ x _ (d.heat_commutes _ hxy)
    intro u z hz
    rw [← d.heat_add ht'.le hs.le,add_comm,d.heat_add hs.le ht'.le] at hz ⊢
    exact he _ _ hz
  have hlim : Tendsto (fun t => (d.heat t x,d.heat t y)) (𝓝[>] (0 : ℝ)) (𝓝 (x,y)) := by
    have h := ((d.heat_continuous x).prodMk (d.heat_continuous y)).tendsto 0
    simp only [d.heat_identity] at h
    exact h.mono_left nhdsWithin_le_nhds
  exact hc.mem_of_tendsto hlim (eventually_mem_nhdsWithin.mono hmem)

end TensorWightman.QFT.Last.Data
