module

public import TensorWightman.MovingTests
public import TensorWightman.ForwardDomain
public import TensorWightman.FiniteConvergence

@[expose] public section

/-!
# Interior convergence and weak convergence of the boundary data

The forward implication applies to arbitrary weakly convergent, bounded
families. For the reverse implication, pointwise convergence in one
neighborhood suffices under the spectral support and product bounds.
-/

noncomputable section
open Set Function Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.Forward
open Profile Tube JointVacuum
open Corr (SpaceTest)
open Schwartz (BoundedAt)

variable {n : ℕ} {J : Set (Fin n)} {T : Functional n}
    {I : Type} {A : I → Functional n} {L : Filter I}

def probe (J : Set (Fin n)) (z : ComplexPoints n) : JointTest n :=
  toPosition n (Lists.pull n (Wightman.System.flip n (Residual.packet (carrier J) (complexPhase n z))))

lemma probe_apply (J : Set (Fin n)) (T : Functional n) (z : ComplexPoints n) :
    T (probe J z) = kernel J T z := rfl

lemma probe_continuous (J : Set (Fin n)) : ContinuousOn (probe J) (domain J) := by
  intro z hz
  have h := (Residual.packet_cont (phase_interior hz)).comp
    (complexPhase n).continuous.continuousAt
  exact ((toPosition n).continuous.continuousAt.comp
    ((Lists.pull n).continuous.continuousAt.comp
      ((Wightman.System.flip n).continuous.continuousAt.comp h))).continuousWithinAt

theorem locally_uniform (J : Set (Fin n))
    (hb : ∀ f : Fin n → SpaceTest, BoundedAt A (product f))
    (hw : ∀ F, Tendsto (fun i => A i F) L (𝓝 (T F))) :
    TendstoLocallyUniformlyOn (fun i => kernel J (A i)) (kernel J T) L (domain J) :=
  Schwartz.uniform_tests (product_bound _ hb) hw (probe_continuous J)

theorem uniform_compact (J : Set (Fin n))
    (hb : ∀ f : Fin n → SpaceTest, BoundedAt A (product f))
    (hw : ∀ F, Tendsto (fun i => A i F) L (𝓝 (T F))) {K : Set (ComplexPoints n)}
    (hk : IsCompact K) (he : K ⊆ domain J) :
    TendstoUniformlyOn (fun i => kernel J (A i)) (kernel J T) L K :=
  (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hk).mp
    ((locally_uniform J hb hw).mono he)

theorem Supported.of_limit [L.NeBot] (ha : ∀ᶠ i in L, Supported J (A i))
    (hw : ∀ F, Tendsto (fun i => A i F) L (𝓝 (T F))) : Supported J T := by
  intro F hc hz
  rw [relative_apply]
  exact tendsto_nhds_unique (hw _) (tendsto_const_nhds.congr'
    (ha.mono fun _ hs => (hs F hc hz).symm))

theorem weak_of_germ (hb : ∀ f : Fin n → SpaceTest, BoundedAt A (product f))
    (ha : ∀ᶠ i in L, Supported J (A i)) (ht : Supported J T)
    {z : ComplexPoints n} (hz : z ∈ domain J)
    (he : ∀ᶠ w in 𝓝 z, Tendsto (fun i => kernel J (A i) w) L (𝓝 (kernel J T w))) :
    ∀ F, Tendsto (fun i => A i F) L (𝓝 (T F)) := by
  intro F
  apply (tendsto_iff_ultrafilter _ _ _).mpr
  intro u hu
  obtain ⟨B,hw⟩ := ultralimit u A hb
  have hs := Supported.of_limit (ha.filter_mono hu) hw
  have e : B = T := by
    apply hs.extension.germ_unique ht.extension hz
    filter_upwards [he] with w h
    exact tendsto_nhds_unique (hw (probe J w)) (h.mono_left hu)
  rw [← e]
  exact hw F

theorem locally_uniform_iff (hb : ∀ f : Fin n → SpaceTest, BoundedAt A (product f))
    (ha : ∀ᶠ i in L, Supported J (A i)) (ht : Supported J T) :
    TendstoLocallyUniformlyOn (fun i => kernel J (A i)) (kernel J T) L (domain J) ↔
      ∀ F, Tendsto (fun i => A i F) L (𝓝 (T F)) := by
  refine ⟨fun e => ?_,locally_uniform J hb⟩
  obtain ⟨y,hy⟩ := directions_nonempty J
  have hz := point_mem 0 hy
  exact weak_of_germ hb ha ht hz (((domain_open J).eventually_mem hz).mono
    fun _ h => e.tendsto_at h)

end TensorWightman.QFT.Forward
