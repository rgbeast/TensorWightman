module

public import TensorWightman.FiniteEstimator

@[expose] public section

/-!
# Gaussian-rational estimation and perturbation of the samples

Rounding the coefficients preserves uniform approximation on a
pointwise bounded family. For any fixed estimator the effect of
data errors is bounded by the sum of the absolute coefficients
times the largest error on the finite support.
-/

noncomputable section
open Set Function Filter Topology
open scoped Real

namespace TensorWightman.QFT.ComponentData
open Profile Tube Multi JointVacuum EuclideanStates Reconstruction

variable {X I : Type} {ε : ℝ}

def evaluateProbe (q : Probe X) (g : X → ℂ) : ℂ :=
  ∑ p : q.1, rationalComplex (q.2 p) * g p.val

def amplification (q : Probe X) : ℝ :=
  ∑ p : q.1, ‖rationalComplex (q.2 p)‖

lemma amplification_nonneg (q : Probe X) : 0 ≤ amplification q :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem probe_error (q : Probe X) (f g : X → ℂ) {η : ℝ}
    (he : ∀ p ∈ q.1, dist (f p) (g p) ≤ η) :
    dist (evaluateProbe q f) (evaluateProbe q g) ≤ amplification q * η := by
  rw [dist_eq_norm,evaluateProbe,evaluateProbe,← Finset.sum_sub_distrib,amplification,
    Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  rw [← mul_sub,norm_mul,← dist_eq_norm]
  exact mul_le_mul_of_nonneg_left (he _ p.property) (norm_nonneg _)

theorem round_estimate (c : X →₀ ℂ) (g : I → X → ℂ)
    (hb : ∀ p, ∃ C : ℝ, ∀ i, ‖g i p‖ ≤ C) (hε : 0 < ε) :
    ∃ q : Probe X, q.1 = c.support ∧
      ∀ i, dist (estimate c (g i)) (evaluateProbe q (g i)) < ε := by
  choose C hC using hb
  choose u hu using fun p : c.support => complex_sequence (c p.val)
  let q : ℕ → Probe X := fun k => ⟨c.support,fun p => u p k⟩
  let B (k : ℕ) := ∑ p : c.support, ‖c p.val - rationalComplex (u p k)‖ * C p.val
  have ht : Tendsto B atTop (𝓝 0) := by
    have h0 (p : c.support) :
        Tendsto (fun k => ‖c p.val - rationalComplex (u p k)‖ * C p.val) atTop (𝓝 0) := by
      simpa using! (((hu p).const_sub (c p.val)).norm.mul_const (C p.val))
    simpa [B] using! tendsto_finsetSum (Finset.univ : Finset c.support) (fun p _ => h0 p)
  obtain ⟨k,hk⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  refine ⟨q k,rfl,fun i => ?_⟩
  have he : estimate c (g i) = ∑ p : c.support, c p.val * g i p.val :=
    (Finset.sum_coe_sort _ (fun p => c p * g i p)).symm
  rw [dist_eq_norm,he,evaluateProbe]
  change ‖_ - ∑ p : c.support, rationalComplex (u p k) * g i p.val‖ < ε
  rw [← Finset.sum_sub_distrib]
  apply lt_of_le_of_lt _ hk
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  rw [← sub_mul,norm_mul]
  exact mul_le_mul_of_nonneg_left (hC _ _) (norm_nonneg _)

variable {Tag : Type} {r : Tag → ℕ} {A : I → Kernels r} {d : ℕ}
    {V : Windows (Fields.Index r)} {R : ℕ → ℕ → Prop}

theorem ProductBoundsThrough.reading_bound (hb : ProductBoundsThrough A d)
    (hr : ∀ n m, R n m → n+m ≤ d) (p : Reading V R) :
    ∃ C : ℝ, ∀ a, ‖reading (A a) p‖ ≤ C := by
  rcases p with ⟨⟨s,t⟩,hst⟩
  let i := (Lists.Cut.atLength _ _).join s.2.1 t.2.1
  let f := laplaceTest ((Lists.Cut.atLength _ _).fuse
    (delta _ (embed s.2.2.val)) (delta _ (embed t.2.2.val)))
  obtain ⟨C,hC⟩ := product_bound _ (hb (hr _ _ hst) i) f
  refine ⟨‖reflectionPhase s.2.1 t.2.1‖ * C,fun a => ?_⟩
  simp only [reading,reflectionEntry_eq,norm_mul]
  exact mul_le_mul_of_nonneg_left (hC a) (norm_nonneg _)

theorem rational_estimate (B : ComponentList r → ℝ) (V : Windows (Fields.Index r))
    (hc : CoversOrders R (2*d)) (hr : ∀ n m, R n m → n+m ≤ 2*d)
    (p : TestPacket r) (hp : p.size ≤ 2*d) (hε : 0 < ε) :
    ∃ q : Probe (Reading V R), ∀ D : Kernels r, Capped D d B →
      dist (packetEval D p) (evaluateProbe q (reading D)) < ε := by
  obtain ⟨c,he⟩ := capped_estimate B V hc p hp (half_pos hε)
  obtain ⟨q,_,hq⟩ := round_estimate c (fun a : ClassOf d B => reading (V := V) (R := R) a.val)
    (ProductBoundsThrough.reading_bound (capped_bounds d B) hr) (half_pos hε)
  refine ⟨q,fun D hD => (dist_triangle _ (estimate c (reading D)) _).trans_lt ?_⟩
  exact (add_lt_add (he D hD) (hq ⟨D,hD⟩)).trans_eq (add_halves ε)

theorem robust_estimate (B : ComponentList r → ℝ) (V : Windows (Fields.Index r))
    (p : TestPacket r) (hp : p.size ≤ 2*d) (hε : 0 < ε) :
    ∃ q : Probe (Reading V (Balanced (2*d))), ∀ D : Kernels r, Capped D d B →
      ∀ (g : Reading V (Balanced (2*d)) → ℂ) (η : ℝ),
      (∀ s ∈ q.1, dist (reading D s) (g s) ≤ η) →
      dist (packetEval D p) (evaluateProbe q g) < ε + amplification q * η := by
  obtain ⟨q,hq⟩ := rational_estimate B V (balanced_covers (2*d)) (fun _ _ h => h.1) p hp hε
  refine ⟨q,fun D hd g _ he => ?_⟩
  exact (dist_triangle _ (evaluateProbe q (reading D)) _).trans_lt
    (add_lt_add_of_lt_of_le (hq D hd) (probe_error q _ _ he))

theorem finite_control (B : ComponentList r → ℝ) (V : Windows (Fields.Index r))
    (p : TestPacket r) (hp : p.size ≤ 2*d) (hε : 0 < ε) :
    ∃ t : Finset (Reading V (Balanced (2*d))), ∃ δ : ℝ, 0 < δ ∧
      ∀ D E : Kernels r, Capped D d B → Capped E d B →
      (∀ s ∈ t, dist (reading D s) (reading E s) ≤ δ) →
      dist (packetEval D p) (packetEval E p) < ε := by
  obtain ⟨q,hq⟩ := rational_estimate B V (balanced_covers (2*d)) (fun _ _ h => h.1)
    p hp (show 0 < ε/3 by positivity)
  have ha := amplification_nonneg q
  let δ := ε/3 / (amplification q + 1)
  have hδ : 0 < δ := div_pos (by positivity) (by positivity)
  have he : amplification q * δ < ε/3 := by
    have e : δ * (amplification q + 1) = ε/3 := div_mul_cancel₀ _ (by positivity)
    nlinarith
  refine ⟨q.1,δ,hδ,fun D E hd hE ht => ?_⟩
  have h₁ := hq D hd
  have h₂ := hq E hE
  rw [dist_comm] at h₂
  have h₃ := (probe_error q _ _ ht).trans_lt he
  exact (dist_triangle _ _ _).trans_lt (show
      dist (packetEval D p) (evaluateProbe q (reading D)) +
        dist (evaluateProbe q (reading D)) (packetEval E p) < ε from by
    linarith [dist_triangle (evaluateProbe q (reading D)) (evaluateProbe q (reading E))
      (packetEval E p)])

theorem finite_control_many (B : ComponentList r → ℝ) (V : Windows (Fields.Index r))
    (s : Finset (TestPacket r)) (hs : ∀ p ∈ s, p.size ≤ 2*d) (hε : 0 < ε) :
    ∃ t : Finset (Reading V (Balanced (2*d))), ∃ δ : ℝ, 0 < δ ∧
      ∀ D E : Kernels r, Capped D d B → Capped E d B →
      (∀ x ∈ t, dist (reading D x) (reading E x) ≤ δ) →
      ∀ p ∈ s, dist (packetEval D p) (packetEval E p) < ε := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨∅,1,one_pos,by simp⟩
  | @insert p s _ ih =>
    obtain ⟨t,δ,hδ,ht⟩ := ih (fun _ h => hs _ (Finset.mem_insert_of_mem h))
    obtain ⟨u,η,hη,hu⟩ := finite_control B V p (hs _ (Finset.mem_insert_self _ _)) hε
    refine ⟨t ∪ u,min δ η,lt_min hδ hη,fun D E h k he x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact hu D E h k fun i hi => (he i (Finset.mem_union_right _ hi)).trans (min_le_right _ _)
    exact ht D E h k (fun i hi => (he i (Finset.mem_union_left _ hi)).trans (min_le_left _ _)) x hx

end TensorWightman.QFT.ComponentData
