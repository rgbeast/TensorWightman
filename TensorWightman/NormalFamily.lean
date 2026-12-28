module

public import TensorWightman.ComplexBalls

@[expose] public section

/-!
# Normal families and convergence on a uniqueness set

Bounds may hold at different stages near different points. The
index filter need not have a countable base. Ultrafilters supply
simultaneous pointwise limits, and local Cauchy estimates give
locally uniform convergence.
-/

noncomputable section
open Set Filter Topology Metric Function
open scoped Real

namespace TensorWightman.QFT.NormalFamily

variable {X I : Type} [NormedAddCommGroup X] {s E : Set X}
    {F : I → X → ℂ} {g : X → ℂ} {L M : Filter I}

def Bounds (F : I → X → ℂ) (L : Filter I) (s : Set X) : Prop :=
  ∀ x ∈ s, ∃ R > 0, closedBall x R ⊆ s ∧
    ∃ C : ℝ, ∀ᶠ i in L, ∀ z ∈ closedBall x R, ‖F i z‖ ≤ C

lemma Bounds.mono (h : Bounds F L s) (hle : M ≤ L) : Bounds F M s := by
  intro x hx
  obtain ⟨r,hr,hs,C,hb⟩ := h x hx
  exact ⟨r,hr,hs,C,hb.filter_mono hle⟩

theorem bounds_of_limit (ho : IsOpen s) (hg : ContinuousOn g s)
    (h : TendstoLocallyUniformlyOn F g L s) : Bounds F L s := by
  intro x hx
  obtain ⟨t,ht,hu⟩ := Metric.tendstoLocallyUniformlyOn_iff.mp h 1 one_pos x hx
  rw [nhdsWithin_eq_nhds.mpr (ho.mem_nhds hx)] at ht
  have hv := (hg.continuousAt (ho.mem_nhds hx)).preimage_mem_nhds (ball_mem_nhds _ one_pos)
  obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem (ho.mem_nhds hx) (inter_mem ht hv))
  refine ⟨r,hr,fun z hz => (hs hz).1,‖g x‖ + 2,?_⟩
  filter_upwards [hu] with i hi z hz
  have h₁ := hi z (hs hz).2.1
  have h₂ : dist (g z) (g x) < 1 := (hs hz).2.2
  have h₃ := dist_triangle (F i z) (g z) (g x)
  rw [dist_comm (F i z) (g z)] at h₃
  linarith [norm_sub_norm_le (F i z) (g x),dist_eq_norm (F i z) (g x)]

lemma Bounds.point_limit {u : Ultrafilter I} (h : Bounds F ↑u s) {x : X} (hx : x ∈ s) :
    ∃ w, Tendsto (fun i => F i x) (u : Filter I) (𝓝 w) := by
  obtain ⟨r,hr,_,C,hb⟩ := h x hx
  have hm : closedBall (0:ℂ) C ∈ u.map (fun i => F i x) := by
    apply Ultrafilter.mem_map.mpr
    exact hb.mono fun i hi => mem_closedBall.mpr (by
      rw [dist_zero_right]
      exact hi x (mem_closedBall_self hr.le))
  obtain ⟨z,_,hz⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds' _ hm
  exact ⟨z,hz⟩

variable [NormedSpace ℂ X]

theorem Bounds.locally_uniform [L.NeBot] (h : Bounds F L s)
    (ho : IsOpen s) (hd : ∀ i, DifferentiableOn ℂ (F i) s)
    (ht : ∀ x ∈ s, Tendsto (fun i => F i x) L (𝓝 (g x))) :
    TendstoLocallyUniformlyOn F g L s := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x hx
  obtain ⟨r,hr,hs,C,hb⟩ := h x hx
  let B := C / (r/2)
  have he (z : X) (hz : z ∈ ball x (r/2)) :
      ∀ᶠ i in L, dist (F i z) (F i x) ≤ B * dist z x :=
    hb.mono (fun i hi => distance_bound ho (hd i) hr hs hi hz)
  have hu : ∀ᶠ z in 𝓝 x, B * dist z x < ε/3 :=
    (continuous_const.mul (continuous_id.dist continuous_const) :
      Continuous (fun z => B * dist z x)).continuousAt.eventually
        (gt_mem_nhds (by simpa using show (0:ℝ) < ε/3 by positivity))
  refine ⟨_,mem_nhdsWithin_of_mem_nhds (inter_mem (ball_mem_nhds _ (half_pos hr)) hu),?_⟩
  filter_upwards [hb,(Metric.tendsto_nhds.mp (ht x hx) (ε/3) (by positivity))] with i hi hi' z hz
  have hz' : z ∈ ball x (r/2) := hz.1
  have hm := hs (smaller_ball hz' (mem_closedBall_self (half_pos hr).le))
  have hg := le_of_tendsto ((ht z hm).dist (ht x hx)) (he z hz')
  have hi'' := distance_bound ho (hd i) hr hs hi hz'
  have hv : B * dist z x < ε/3 := hz.2
  rw [dist_comm] at hi'
  rw [dist_comm] at hi''
  change dist (F i x) (F i z) ≤ B * dist z x at hi''
  linarith [dist_triangle (g z) (g x) (F i z),dist_triangle (g x) (F i x) (F i z)]

variable [ProperSpace X]

theorem Bounds.ultralimit (h : Bounds F L s) (ho : IsOpen s)
    (hd : ∀ i, DifferentiableOn ℂ (F i) s) (u : Ultrafilter I) (hu : ↑u ≤ L) :
    ∃ G, DifferentiableOn ℂ G s ∧ TendstoLocallyUniformlyOn F G (u : Filter I) s := by
  let G : X → ℂ := fun x => limUnder (u : Filter I) (fun i => F i x)
  have ht := (h.mono hu).locally_uniform (g := G) ho hd
    (fun _ hx => tendsto_nhds_limUnder ((h.mono hu).point_limit hx))
  exact ⟨_,(derivative_limit ho hd ht).1,ht⟩

omit [ProperSpace X] in
def Determines (s E : Set X) : Prop :=
  E ⊆ s ∧ ∀ {f g : X → ℂ}, DifferentiableOn ℂ f s → DifferentiableOn ℂ g s →
    EqOn f g E → EqOn f g s

theorem Bounds.vitali [L.NeBot] (h : Bounds F L s) (ho : IsOpen s)
    (hd : ∀ i, DifferentiableOn ℂ (F i) s) (hs : Determines s E)
    (hg : DifferentiableOn ℂ g s) (he : ∀ x ∈ E, Tendsto (fun i => F i x) L (𝓝 (g x))) :
    TendstoLocallyUniformlyOn F g L s := by
  apply h.locally_uniform ho hd
  intro x hx
  apply (tendsto_iff_ultrafilter _ _ _).mpr
  intro u hu
  obtain ⟨G,hG,ht⟩ := h.ultralimit ho hd u hu
  have e : EqOn G g E := fun y hy =>
    tendsto_nhds_unique (ht.tendsto_at (hs.1 hy)) ((he y hy).mono_left hu)
  rw [← hs.2 hG hg e hx]
  exact ht.tendsto_at hx

theorem vitali_iff [L.NeBot] (ho : IsOpen s)
    (hd : ∀ i, DifferentiableOn ℂ (F i) s) (hs : Determines s E) :
    (∃ g, DifferentiableOn ℂ g s ∧ TendstoLocallyUniformlyOn F g L s) ↔
      Bounds F L s ∧ ∀ x ∈ E, ∃ z, Tendsto (fun i => F i x) L (𝓝 z) := by
  constructor
  · rintro ⟨g,hg,ht⟩
    exact ⟨bounds_of_limit ho hg.continuousOn ht,fun x hx => ⟨g x,ht.tendsto_at (hs.1 hx)⟩⟩
  rintro ⟨hb,he⟩
  obtain ⟨u,hu⟩ := Ultrafilter.exists_le L
  obtain ⟨g,hg,ht⟩ := hb.ultralimit ho hd u hu
  refine ⟨g,hg,hb.vitali ho hd hs hg ?_⟩
  intro x hx
  obtain ⟨z,hz⟩ := he x hx
  rw [tendsto_nhds_unique (ht.tendsto_at (hs.1 hx)) (hz.mono_left hu)]
  exact hz

end TensorWightman.QFT.NormalFamily
