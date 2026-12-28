module

public import TensorWightman.PacketLocality

@[expose] public section

/-!
# A separating vacuum for local packets

Reeh–Schlieder implies that the vacuum separates operators commuting
with a nonempty open region. A single region suffices for a whole
finite family of compact joint packets, including different arities.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT
open Profile Tube Reconstruction JointVacuum
open ComponentData (ComponentList TestPacket elementaryPacket InRegion liftList)
open TensorLabels (component)
open Fields (Index)
open Reeh (Inside Localized)

variable {Tag : Type} {r : Tag → ℕ} {n : ℕ} {U V : Set H4} {I : Type} [Fintype I]

namespace ComponentData

lemma localized_lift (l : ComponentList r) : Localized U (liftList l) ↔ Localized U l := by
  induction l with
  | nil => simp [liftList,Localized]
  | cons a l ih =>
    change Localized U ((component a.1,a.2)::liftList l) ↔ _
    rw [Reeh.localized_cons,Reeh.localized_cons,ih]

def interior (B : ℝ) := {x : H4 | Cluster.extent x < B}

lemma interior_open (B : ℝ) : IsOpen (interior B) :=
  isOpen_lt Cluster.extent_cont continuous_const

lemma exterior_separated (B : ℝ) :
    ∀ x ∈ interior B, ∀ y ∈ Reeh.exterior B, Last.square (x-y) < 0 :=
  fun _ hx _ hy => Cluster.outside_cone (lt_trans hx hy)

lemma eventually_interior {a : TestPacket r} (ha : HasCompactSupport ⇑a.test) :
    ∀ᶠ B : ℝ in atTop, InRegion (interior B) a := by
  have hk (k : Fin a.size) :
      ∀ᶠ B : ℝ in atTop, ∀ x ∈ tsupport a.test, Cluster.extent (x k) < B := by
    obtain ⟨M,h⟩ := ha.exists_bound_of_continuousOn
      (Cluster.extent_cont.comp (continuous_apply k)).continuousOn
    exact (eventually_gt_atTop M).mono fun _ hb x hx =>
      lt_of_le_of_lt ((le_abs_self _).trans (h x hx)) hb
  exact (eventually_all.mpr hk).mono fun _ h x hx k => h k x hx

end ComponentData

namespace OperatorTheory.System
variable (X : System r)

theorem local_total (hu : IsOpen U) (hne : U.Nonempty) :
    Last.Total (fun l : {l : ComponentList r // Localized U l} => X.ket l.1) := by
  have h := X.matches_kernels.represents.realizes X.axioms
  have ht := h.local_samples hu hne (TensorLabels.span r) 0
  apply Reeh.total_of_inner
  intro x hx
  apply ht.test
  intro p
  obtain ⟨l,hl⟩ := ComponentData.of_sample (p := p.1)
    (fun a ha => ⟨(p.2 a ha).1,mem_univ _⟩)
  have hq : Localized U (liftList l) := hl.symm ▸ Reeh.selected_local p.2
  have he : X.model.ket p.1 = X.ket l := (congrArg X.model.ket hl.symm).trans (X.ket_eq l)
  have hz : ⟪x,X.ket l⟫_ℂ = 0 := hx ⟨l,(ComponentData.localized_lift l).mp hq⟩
  change ⟪(X.model.ket p.1 : X.E),x⟫_ℂ = 0
  erw [he,← inner_conj_symm,hz,map_zero]

theorem commutant_separating {A : X.borchers →ₗ[ℂ] X.borchers} (ha : Adjointable A)
    (hu : IsOpen U) (hne : U.Nonempty) (hc : X.CommutesIn U A)
    (hz : A X.ground = 0) : A = 0 := by
  let a := fun l : {l : ComponentList r // Localized U l} => X.basisVector l.1
  refine ha.ext Adjointable.zero X.borchers_dense a (X.local_total hu hne) ?_
  rintro ⟨l,hl⟩
  change A (X.basisVector l) = 0
  rw [X.basisVector_eq,← X.act_ground,
    X.commutes_packet ha hu hc _ (ComponentData.elementary_region hl),hz,map_zero]

def combination (p : I → TestPacket r) (c : I → ℂ) : X.borchers →ₗ[ℂ] X.borchers :=
  ∑ i, c i • X.act (p i)

lemma combination_adjointable (p : I → TestPacket r) (c : I → ℂ) :
    Adjointable (X.combination p c) :=
  Adjointable.sum (fun i => (X.act_adjointable (p i)).smul (c i))

lemma combination_ground (p : I → TestPacket r) (c : I → ℂ) :
    (X.combination p c X.ground : X.E) = ∑ i, c i • X.packet (p i) := by
  simp only [combination,LinearMap.sum_apply,LinearMap.smul_apply,X.act_ground,
    Submodule.coe_sum,Submodule.coe_smul_of_tower,state]

theorem region_separating {p : I → TestPacket r} {c : I → ℂ}
    (hu : IsOpen U) (hv : IsOpen V) (hne : V.Nonempty)
    (hs : ∀ x ∈ U, ∀ y ∈ V, Last.square (x-y) < 0) (hp : ∀ i, InRegion U (p i))
    (hz : ∑ i, c i • X.packet (p i) = 0) :
    X.combination p c = 0 := by
  refine X.commutant_separating (X.combination_adjointable p c) hv hne ?_
    (Subtype.ext ((X.combination_ground p c).trans hz))
  intro j f hf x
  simp only [combination,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul]
  exact Finset.sum_congr rfl fun i _ => congrArg (c i • ·)
    (X.spacelike_commutant hu hs (hp i) j f hf x)

theorem packet_separating {p : I → TestPacket r} {c : I → ℂ}
    (hp : ∀ i, HasCompactSupport ⇑(p i).test) :
    X.combination p c = 0 ↔ ∑ i, c i • X.packet (p i) = 0 := by
  constructor
  · intro h
    rw [← X.combination_ground,h]
    rfl
  intro hz
  obtain ⟨B,hB⟩ := (eventually_all.mpr (fun i =>
    ComponentData.eventually_interior (hp i))).exists
  exact X.region_separating (ComponentData.interior_open B) (Reeh.exterior_open B)
    (Reeh.exterior_inhabited B) (ComponentData.exterior_separated B) hB hz

end OperatorTheory.System
end TensorWightman.QFT
