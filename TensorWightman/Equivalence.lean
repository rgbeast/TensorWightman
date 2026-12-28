module

public import TensorWightman.OperatorAxioms

@[expose] public section

/-!
# Equivalent Wightman hypotheses and existence of a realization

`Standard` uses compact joint tests for locality and for support on
the conserved cone, and the cluster property along every spacelike ray.
`Axioms` allows a single common sequence and omits the zero-total condition
in the carrier. Both are equivalent to the word axioms and to existence
of a realization. The stronger uniform spacelike limit is a conclusion.
-/

noncomputable section
open MeasureTheory Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.JointVacuum
open Profile Tube Wightman Reconstruction
open Corr (SpaceTest)
open Cluster (Escapes margin)

variable {L : Type} [AddCommGroup L] [Module ℂ L] {n : ℕ} {R : Labels L}

lemma spacelike_escapes {v : H4} (hv : Last.square v < 0) :
    Escapes atTop (fun t : ℝ => t • v) := by
  have hp : 0 < margin v := by
    unfold margin
    unfold Last.square at hv
    nlinarith [sq_abs (v 3), norm_nonneg (Last.spatial v), abs_nonneg (v 3)]
  refine (tendsto_id.atTop_mul_const hp).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have he : Last.spatial (t • v) = t • Last.spatial v := map_smul Cluster.spaceMap t v
  simp only [margin,he,norm_smul,Real.norm_eq_abs,show (t • v) 3 = t * v 3 from rfl,abs_mul,
    abs_of_nonneg ht,id_eq,mul_sub]

/-- The spacelike limit holds uniformly as the distance to the light cone
tends to infinity. The index filter need not be countably generated. -/
theorem Model.Realizes.uniform_cluster {M : Model L} {S : Distributions L}
    (h : M.Realizes S R) {ι : Type*} {l : Filter ι} {z : ι → H4}
    (hz : Tendsto (fun j => margin (z j)) l atTop) (a b : PositionPacket L) :
    Tendsto (fun j => S.coefficient a b (z j)) l (𝓝 (conj (S.value a) * S.value b)) := by
  have he : Escapes (comap margin atTop) id := tendsto_comap
  exact (h.cluster he a b).comp (tendsto_comap_iff.mpr hz)

def conservedCone (n : ℕ) : Set (Points n) :=
  {p | ∑ j, p j = 0 ∧ Lists.sums p ∈ causal n}

namespace Distributions
variable (S : Distributions L)

def LocalCompact : Prop :=
  ∀ {n : ℕ} (i : Fin (n+2) → L) (k : Fin (n+1)) (F : JointTest (n+2)),
    HasCompactSupport ⇑F → tsupport F ⊆ spacelike k →
    S.D i F = S.D (i ∘ adjacent k) (permute (adjacent k) F)

def SpectrumConserved : Prop :=
  ∀ {n : ℕ} (i : Fin n → L), Carriers.OnCompact (conservedCone n) (S.momentum i)

def ClusterRays : Prop :=
  ∀ v : H4, Last.square v < 0 → ∀ a b,
    Tendsto (fun t : ℝ => S.coefficient a b (t • v))
      atTop (𝓝 (conj (S.value a) * S.value b))

/-- Distributional hypotheses for bosonic labels in four dimensions. -/
structure Standard (R : Labels L) : Prop where
  covariant : S.Covariant R
  locality : S.LocalCompact
  spectrum : S.SpectrumConserved
  cluster : S.ClusterRays

theorem local_compact_iff : S.LocalCompact ↔ S.Local := by
  refine ⟨fun h => ?_,fun h _ i k F _ => h i k F⟩
  intro n i k F hs
  let T := S.D i - (S.D (i ∘ adjacent k)).comp (permute (adjacent k))
  have hc : Carriers.OnCompact (spacelike k)ᶜ T := by
    intro G hg hz
    apply sub_eq_zero.mpr
    apply h i k G hg
    intro x hx
    by_contra hn
    exact (notMem_tsupport_iff_eventuallyEq.mpr (hz x hn)) hx
  have he : T F = 0 := by
    refine (germ_eq hc (spacelike_open k).isClosed_compl (f := F) (g := 0) ?_).trans
      (map_zero _)
    intro x hx
    exact notMem_tsupport_iff_eventuallyEq.mp fun h => hx (hs h)
  exact sub_eq_zero.mp he

lemma sequence_of_rays (h : S.ClusterRays) : S.Clusters := by
  let v : H4 := WithLp.toLp 2 ![1,0,0,0]
  have hv : Last.square v < 0 := by
    rw [Last.square,Last.magnitude]
    norm_num [v]
  exact ⟨fun n => (n : ℝ) • v,fun a b => (h v hv a b).comp tendsto_natCast_atTop_atTop⟩

theorem standard_iff : S.Standard R ↔ S.Axioms R := by
  constructor
  · intro h
    exact ⟨h.covariant,S.local_compact_iff.mp h.locality,
      fun i F hf hz => h.spectrum i F hf (fun p hp => hz p hp.2),S.sequence_of_rays h.cluster⟩
  · intro h
    exact ⟨h.covariant,S.local_compact_iff.mpr h.locality,
      fun i F _ hz => S.conserved_support h i F (fun p ht hc => hz p ⟨ht,hc⟩),
      fun _ hv => (S.realizes h).cluster (spacelike_escapes hv)⟩

/-- Realize the word restriction without assuming the joint hypotheses. -/
def fromWords (hw : Conditions S.words R) : Model L where
  Space := S.words.Hilbert
  data := Functionals.physical hw
  fields := Functionals.observables hw

theorem realizes_fromWords (hw : Conditions S.words R) : (S.fromWords hw).Realizes S R where
  adjoint := rfl
  adjoint_action := hw.covariant.adjoint
  action := fun _ => rfl
  vacuum := by
    intro n i
    apply ContinuousLinearMap.ext
    intro F
    change kernel hw i (toMomentum n F) = _
    erw [S.family.recovery hw i]
    exact congrArg (S.D i) (position_momentum F)

theorem axioms_iff : S.Axioms R ↔ Conditions S.words R := by
  refine ⟨S.conditions,fun h => ⟨(S.covariant_iff R).mpr h.covariant,
    S.local_iff.mpr h.locality,?_,(S.realizes_fromWords h).clusters⟩⟩
  intro n i F _ hz
  change S.family.K i F = 0
  rw [← S.family.recovery h]
  exact support h i F (fun p _ hp => hz p hp)

theorem standard_iff_conditions : S.Standard R ↔ Conditions S.words R :=
  S.standard_iff.trans S.axioms_iff

/-- The operator and distributional formulations use the same label
action. The model on the right may have an enlarged invariant domain. -/
theorem standard_iff_realizable : S.Standard R ↔ ∃ M : Model L, M.Realizes S R :=
  ⟨fun h => ⟨S.reconstruct (S.standard_iff.mp h),S.realizes _⟩,
    fun ⟨_,h⟩ => S.standard_iff_conditions.mpr h.conditions⟩

end Distributions
end TensorWightman.QFT.JointVacuum
