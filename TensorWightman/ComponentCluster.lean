module

public import TensorWightman.ComponentSymmetry

@[expose] public section

/-!
# Cluster limits and the component axioms

All tests in `Axioms` refer to the original tensor components.
No limit on the completed Hilbert space is assumed.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.ComponentData
open Profile Tube Reconstruction JointVacuum
open Fields (Index)
open TensorLabels (Space component labels)

variable {Tag : Type} {r : Tag → ℕ} {n m : ℕ}

def factorLeft (z : ℂ) : ℂ →ₛₗ[starRingEnd ℂ] ℂ where
  toFun x := conj x * z
  map_add' x y := by simp only [map_add,add_mul]
  map_smul' c x := by simp only [smul_eq_mul,map_mul,mul_assoc]

def factorRight (z : ℂ) : ℂ →ₗ[ℂ] ℂ where
  toFun y := conj z * y
  map_add' x y := by simp only [mul_add]
  map_smul' c x := by simp only [RingHom.id_apply,smul_eq_mul,mul_left_comm]

namespace Data
variable (X : Data r)

def Clusters : Prop :=
  ∀ v : H4, Last.square v < 0 → ∀ a b : PositionPacket (Index r),
    Tendsto (fun t : ℝ => mixed X.D a (b.move (t • v))) atTop
      (𝓝 (conj (X.D a.labels a.test) * X.D b.labels b.test))

structure Axioms : Prop where
  covariant : X.Covariant
  locality : X.Local
  spectrum : X.Spectrum
  cluster : X.Clusters

lemma extended_cluster (h : X.Clusters) (v : H4) (hv : Last.square v < 0)
    (F : JointTest n) (G : JointTest m) (u : Fin n → Space r) (w : Fin m → Space r) :
    Tendsto (fun t : ℝ => X.pair F (translate m (t • v) G) u w) atTop
      (𝓝 (conj (X.lifted u F) * X.lifted w G)) := by
  let H (t : ℝ) := translate m (t • v) G
  refine Slots.limit (fun t => X.pair_left F (H t) w)
    ((X.slots F).post_star (factorLeft (X.lifted w G))) (fun i => ?_) u
  change Tendsto (fun t => X.pair F (H t) (component ∘ i) w) atTop
    (𝓝 (conj (X.lifted (component ∘ i) F) * X.lifted w G))
  rw [X.lifted_component]
  refine Slots.limit (fun t => X.pair_right F (H t) (component ∘ i))
    ((X.slots G).post (factorRight (X.D i F))) (fun j => ?_) w
  change Tendsto (fun t => X.pair F (H t) (component ∘ i) (component ∘ j)) atTop
    (𝓝 (conj (X.D i F) * X.lifted (component ∘ j) G))
  simp_rw [X.pair_component,X.lifted_component]
  exact h v hv ⟨n,i,F⟩ ⟨m,j,G⟩

theorem cluster_iff : X.Clusters ↔ X.distributions.ClusterRays := by
  constructor
  · intro h v hv a b
    exact X.extended_cluster h v hv a.test b.test a.labels b.labels
  · intro h v hv a b
    have he := h v hv ⟨a.size,component ∘ a.labels,a.test⟩ ⟨b.size,component ∘ b.labels,b.test⟩
    change Tendsto (fun t : ℝ => X.pair a.test (translate b.size (t • v) b.test)
      (component ∘ a.labels) (component ∘ b.labels)) atTop
      (𝓝 (conj (X.lifted (component ∘ a.labels) a.test) * X.lifted (component ∘ b.labels) b.test))
      at he
    simp_rw [X.pair_component,X.lifted_component] at he
    exact he

theorem axioms_iff : X.Axioms ↔ X.distributions.Standard (labels r) :=
  ⟨fun h => ⟨X.covariant_iff.mp h.covariant,X.local_iff.mp h.locality,
    X.spectrum_iff.mp h.spectrum,X.cluster_iff.mp h.cluster⟩,
   fun h => ⟨X.covariant_iff.mpr h.covariant,X.local_iff.mpr h.locality,
    X.spectrum_iff.mpr h.spectrum,X.cluster_iff.mpr h.cluster⟩⟩

theorem word_iff : X.Axioms ↔ Conditions X.distributions.words (labels r) :=
  X.axioms_iff.trans X.distributions.standard_iff_conditions

end Data
end TensorWightman.QFT.ComponentData
