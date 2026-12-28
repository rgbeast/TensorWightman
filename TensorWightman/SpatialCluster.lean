module

public import TensorWightman.GapCriterion

@[expose] public section

/-!
# Uniform spatial clustering in component notation

The full margin limit is uniform over spacelike directions. Conversely,
purely spatial clustering along the first lattice axis already supplies
the countable diagonal checks. No mass gap or countability of species
is needed.
-/

noncomputable section
open Function Filter Set Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.ComponentData
open Profile Tube Reconstruction JointVacuum
open Fields (Index)
open TensorLabels (component)

variable {Tag : Type} {r : Tag → ℕ} {D : Kernels r} {n m : ℕ}

theorem WightmanAxioms.mixed_limit (h : WightmanAxioms D)
    {I : Type*} {L : Filter I} {z : I → H4} (hz : Tendsto (fun t => Cluster.margin (z t)) L atTop)
    (a b : TestPacket r) :
    Tendsto (fun t => mixed D a (b.move (z t))) L
      (𝓝 (conj (D a.labels a.test) * D b.labels b.test)) := by
  let X := h.data
  have he := (h.represents.realizes h).uniform_cluster hz
    ⟨a.size,component ∘ a.labels,a.test⟩ ⟨b.size,component ∘ b.labels,b.test⟩
  change Tendsto (fun t => X.pair a.test (translate b.size (z t) b.test)
    (component ∘ a.labels) (component ∘ b.labels)) L
    (𝓝 (conj (X.lifted (component ∘ a.labels) a.test) * X.lifted (component ∘ b.labels) b.test))
    at he
  simp_rw [X.pair_component,X.lifted_component] at he
  exact he

theorem WightmanAxioms.ordered_limit (h : WightmanAxioms D)
    {I : Type*} {L : Filter I} {z : I → H4} (hz : Tendsto (fun t => Cluster.margin (z t)) L atTop)
    (i : Fin n → Index r) (j : Fin m → Index r) (F : JointTest n) (G : JointTest m) :
    Tendsto (fun t => D (Fin.append i j) (JointVacuum.tensor F (translate m (z t) G))) L
      (𝓝 (D i F * D j G)) := by
  let a : TestPacket r := ⟨n,i,F⟩
  let b : TestPacket r := ⟨m,j,G⟩
  have hh := h.mixed_limit hz (packetStar a) b
  have he : D (packetStar a).labels (packetStar a).test = conj (D i F) :=
    hermiticity h.data.positive a
  rw [he,starRingEnd_self_apply] at hh
  simp only [mixed_ordered,packetStar_twice] at hh
  exact hh

def SpatialClusters (D : Kernels r) : Prop :=
  ∀ {n m : ℕ} (i : Fin n → Index r) (j : Fin m → Index r) (F : JointTest n) (G : JointTest m)
    (ε : ℝ), 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ a : H4, a 3 = 0 → R < ‖Last.spatial a‖ →
      ‖D (Fin.append i j) (JointVacuum.tensor F (translate m a G)) - D i F * D j G‖ < ε

theorem WightmanAxioms.spatial (h : WightmanAxioms D) : SpatialClusters D := by
  intro n m i j F G ε hε
  have hz : Cluster.Escapes (comap Cluster.margin atTop) id := tendsto_comap
  have hh := Metric.tendsto_nhds.mp (h.ordered_limit hz i j F G) ε hε
  obtain ⟨s,hs,he⟩ := mem_comap.mp hh
  obtain ⟨R,hR⟩ := mem_atTop_sets.mp hs
  refine ⟨max 1 R,lt_of_lt_of_le zero_lt_one (le_max_left _ _),fun a ha hb => ?_⟩
  rw [← dist_eq_norm]
  apply he
  apply hR
  simpa only [Cluster.margin,ha,abs_zero,sub_zero] using!
    ((le_max_right 1 R).trans hb.le)

theorem SpatialClusters.steps (hs : SpatialClusters D)
    (i : Fin n → Index r) (j : Fin m → Index r) (F : JointTest n) (G : JointTest m) :
    Tendsto (fun t => D (Fin.append i j)
      (JointVacuum.tensor F (translate m (Testing.steps t) G))) atTop (𝓝 (D i F * D j G)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨R,_,hR⟩ := hs i j F G ε hε
  filter_upwards [Testing.escapes.eventually (eventually_gt_atTop R)] with t ht
  have he : Testing.steps t 3 = 0 := by simp [Testing.steps,Testing.axis]
  rw [dist_eq_norm]
  exact hR _ he (by simpa only [Cluster.margin,he,abs_zero,sub_zero] using! ht)

theorem Kinematics.wightman_of_diagonal_steps (h : Kinematics D)
    (step : ∀ a : TestPacket r, Tendsto (fun t => mixed D a (a.move (Testing.steps t))) atTop
      (𝓝 (conj (D a.labels a.test) * D a.labels a.test))) : WightmanAxioms D := by
  apply (wightman_iff h.data).mpr
  apply Testing.axioms_of_diagonal h.data h.covariance h.locality h.spectrum
  intro p
  let l := Testing.unpack p
  let a := (packet l).position
  have he (x : H4) : (packet (shiftWord x l)).position = a.move x := by
    rw [packet_shift,← Packet.position_momentum (packet l),← PositionPacket.move_momentum,
      PositionPacket.momentum_position]
  have e : D a.labels a.test = read D l := by
    change packetEval D (packet l).position = _
    rw [in_position,elementary_eval]
  have hh := step a
  rw [e] at hh
  change Tendsto (fun t => coefficient D l l (Testing.steps t)) _ _
  simp only [coefficient,← mixed_read,he]
  exact hh

theorem Kinematics.wightman_of_spatial (h : Kinematics D) (hs : SpatialClusters D) :
    WightmanAxioms D := by
  have step (a b : TestPacket r) :
      Tendsto (fun t => mixed D a (b.move (Testing.steps t))) atTop
        (𝓝 (conj (D a.labels a.test) * D b.labels b.test)) := by
    simp only [mixed_ordered,ordered,packetStar,PositionPacket.move]
    rw [← hermiticity (D := D) h.data.positive a]
    exact hs.steps _ _ _ _
  exact h.wightman_of_diagonal_steps fun a => step a a

theorem spatial_iff : WightmanAxioms D ↔ Kinematics D ∧ SpatialClusters D :=
  ⟨fun h => ⟨h.kinematics,h.spatial⟩,fun h => h.1.wightman_of_spatial h.2⟩

end TensorWightman.QFT.ComponentData
