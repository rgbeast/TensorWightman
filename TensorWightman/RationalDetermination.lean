module

public import TensorWightman.OpenDetermination

@[expose] public section

/-!
# Exact determination by rational Euclidean samples

The set of sample configurations is countable in each arity. A different
nonempty open set may be used for every arity. This is an injectivity
result for exact values and supplies no stability estimate.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace

namespace TensorWightman.QFT.ComponentData
open Profile Tube Reconstruction JointVacuum Multi
open Fields (Index basis)
open TensorLabels (Space)

variable {Tag : Type} {r : Tag → ℕ} {n : ℕ} {D B : Kernels r}

abbrev RationalPoints (n : ℕ) := Fin n → ℚ × ℚ × ℚ × ℚ

def embed (q : RationalPoints n) : Points n :=
  fun i => ((q i).1,(q i).2.1,(q i).2.2.1,(q i).2.2.2)

lemma rational_sequence (x : ℝ) : ∃ s : ℕ → ℚ, Tendsto (fun j => (s j : ℝ)) atTop (𝓝 x) := by
  obtain ⟨s,hs,ht⟩ := mem_closure_iff_seq_limit.mp (Rat.denseRange_cast (𝕜 := ℝ) x)
  choose q hq using hs
  exact ⟨q,by simpa only [show (fun j => (q j : ℝ)) = s from funext hq] using! ht⟩

lemma sample_sequence (x : Points n) :
    ∃ s : ℕ → RationalPoints n, Tendsto (fun j => embed (s j)) atTop (𝓝 x) := by
  choose q hq using rational_sequence
  refine ⟨fun j i => (q (x i).1 j,q (x i).2.1 j,q (x i).2.2.1 j,q (x i).2.2.2 j),?_⟩
  apply tendsto_pi_nhds.mpr
  intro i
  exact (hq _).prodMk_nhds ((hq _).prodMk_nhds ((hq _).prodMk_nhds (hq _)))

lemma eventually_injective {x : Points n} (hx : Injective x) :
    ∀ᶠ y in 𝓝 x, Injective y := by
  have he : ∀ᶠ y in 𝓝 x, ∀ i j, i ≠ j → y i ≠ y j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => False.elim (h hij)
    exact ((isOpen_ne_fun (continuous_apply i) (continuous_apply j)).eventually_mem
      (hx.ne hij)).mono fun _ h _ => h
  exact he.mono fun _ h i j hij => by_contra fun hn => h i j hn hij

namespace WightmanAxioms

/-- Agreement at all *distinct* rational configurations in one open
region per arity. No relation between the sizes of the regions is needed. -/
def SameSamples (h : WightmanAxioms D) (k : WightmanAxioms B) : Prop :=
  ∀ n, ∃ V : Set (Points n), IsOpen V ∧ V.Nonempty ∧
    ∀ (i : Fin n → Index r) (q : RationalPoints n), embed q ∈ V → Injective (embed q) →
      h.schwinger (basis ∘ i) (embed q) = k.schwinger (basis ∘ i) (embed q)

variable (h : WightmanAxioms D) (k : WightmanAxioms B)

theorem samples_iff : h.SameSamples k ↔ @D = @B := by
  constructor
  · intro hs
    apply h.open_determination k
    intro n
    obtain ⟨V,hv,hn,he⟩ := hs n
    refine ⟨V,hv,hn,?_⟩
    intro i x hx hi
    obtain ⟨s,ht⟩ := sample_sequence x
    have ha := (h.analytic (basis ∘ i) x hi).continuousAt.tendsto.comp ht
    have hb := (k.analytic (basis ∘ i) x hi).continuousAt.tendsto.comp ht
    apply tendsto_nhds_unique (ha.congr' _) hb
    filter_upwards [ht.eventually (hv.eventually_mem hx),
      ht.eventually (eventually_injective hi)] with j hj hj'
    exact he i (s j) hj hj'
  intro he
  subst B
  exact fun _ => ⟨univ,isOpen_univ,univ_nonempty,fun _ _ _ _ => rfl⟩

theorem unitary_of_samples (hs : h.SameSamples k)
    {M N : Model (Space r)} (hm : Represents D M) (hn : Represents B N) :
    ∃! U : M.Space ≃ₗᵢ[ℂ] N.Space, Model.Intertwines (M := M) (N := N) U :=
  h.unitary_of_germs k ((h.agrees_iff k).mpr ((h.samples_iff k).mp hs)) hm hn

end WightmanAxioms
end TensorWightman.QFT.ComponentData
