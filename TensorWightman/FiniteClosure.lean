module

public import TensorWightman.RationalEstimator

@[expose] public section

/-!
# Finite observations and weak closure

The witnesses to different finite experiments may be unrelated.
Ordering the experiments by inclusion and accuracy constructs one
net converging weakly through the requested order. This formulation
does not require a countability hypothesis on species.
-/

noncomputable section
open Set Function Filter Topology
open scoped Real

namespace TensorWightman.QFT.ComponentData
open Profile Tube Multi JointVacuum EuclideanStates Reconstruction
open Fields (Index)

variable {Tag I : Type} {r : Tag → ℕ} {D : Kernels r} {A : I → Kernels r}
    {V : Windows (Index r)} {R : ℕ → ℕ → Prop} {d : ℕ} {L : Filter I}
    {P : Kernels r → Prop} {B : ComponentList r → ℝ}

abbrev Experiment (V : Windows (Index r)) (R : ℕ → ℕ → Prop) :=
  Finset (Reading V R) × ℕ

def FiniteAdherence (D : Kernels r) (V : Windows (Index r)) (R : ℕ → ℕ → Prop)
    (d : ℕ) (B : ComponentList r → ℝ) (P : Kernels r → Prop) : Prop :=
  ∀ t : Finset (Reading V R), ∀ ε : ℝ, 0 < ε → ∃ E : Kernels r, P E ∧ Capped E d B ∧
    ∀ s ∈ t, dist (reading E s) (reading D s) < ε

theorem FiniteAdherence.net (h : FiniteAdherence D V R d B P)
    (hs : SpectralThrough D (2*d)) (hc : CoversOrders R (2*d)) :
    ∃ A : Experiment V R → Kernels r, (∀ a, P (A a) ∧ Capped (A a) d B) ∧
      WeakLimitThrough A atTop D (2*d) := by
  classical
  choose A hA using fun a : Experiment V R => h a.1 (1 / ((a.2 : ℝ) + 1)) (by positivity)
  have ha : ∀ a, Truncated (A a) (2*d) := fun a => (hA a).2.1.1
  have hb : DiagonalThrough A d :=
    fun l hl => ⟨B l,fun a => (hA a).2.1.2 l hl⟩
  have hk : Tendsto (fun a : Experiment V R => a.2) atTop atTop := by
    apply tendsto_atTop.2
    intro k
    exact (eventually_ge_atTop (∅,k)).mono fun _ h => h.2
  have he : EntryLimit A atTop D V R := by
    intro s t hr
    let x : Reading V R := ⟨(s,t),hr⟩
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [eventually_ge_atTop ({x},0),
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hk).eventually (gt_mem_nhds hε)] with a hm hl
    have hx : x ∈ a.1 := hm.1 (Finset.mem_singleton_self _)
    exact ((hA a).2.2 x hx).trans hl
  refine ⟨A,fun a => ⟨(hA a).1,(hA a).2.1⟩,?_⟩
  exact EntryLimit.spectral he hc ((truncated_bounds_iff ha).mp hb)
    (Eventually.of_forall fun a => (ha a).spectral) hs

theorem WeakLimitThrough.finite_adherence [L.NeBot] (w : WeakLimitThrough A L D (2*d))
    (ha : ∀ᶠ i in L, P (A i) ∧ Capped (A i) d B) (V : Windows (Index r))
    (hr : ∀ n m, R n m → n+m ≤ 2*d) : FiniteAdherence D V R d B P := by
  intro t ε hε
  have hv (s : Reading V R) : ∀ᶠ i in L, dist (reading (A i) s) (reading D s) < ε :=
    Metric.tendsto_nhds.mp (w.entries V hr s.val.1 s.val.2 s.property) _ hε
  obtain ⟨i,⟨hp,hb⟩,hi⟩ := (ha.and ((eventually_all_finset t).mpr (fun s _ => hv s))).exists
  exact ⟨A i,hp,hb,hi⟩

theorem finite_adherence_iff (hs : SpectralThrough D (2*d)) (V : Windows (Index r))
    (B : ComponentList r → ℝ) (P : Kernels r → Prop) :
    FiniteAdherence D V (Balanced (2*d)) d B P ↔
      ∃ A : Experiment V (Balanced (2*d)) → Kernels r,
        (∀ a, P (A a) ∧ Capped (A a) d B) ∧ WeakLimitThrough A atTop D (2*d) := by
  classical
  refine ⟨fun h => h.net hs (balanced_covers _),?_⟩
  rintro ⟨A,ha,w⟩
  exact w.finite_adherence (Eventually.of_forall ha) V (fun _ _ h => h.1)

theorem FiniteAdherence.truncated (h : FiniteAdherence D V R d B P)
    (hs : SpectralThrough D (2*d)) (hc : CoversOrders R (2*d)) : Truncated D (2*d) := by
  classical
  obtain ⟨A,ha,w⟩ := h.net hs hc
  exact w.truncated (Eventually.of_forall fun a => (ha a).2.1)

end TensorWightman.QFT.ComponentData
