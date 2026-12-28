module

public import TensorWightman.SchwingerInjective

@[expose] public section

/-!
# Determination on arbitrary open sets of Euclidean configurations

Ordinary basis tensors acquire one factor of `i` per time index.
The phases never vanish. Agreement of all components on an arbitrary
nonempty open set in each arity therefore identifies the entire theory.
There is no positive-time or time-ordering requirement on those sets.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.ComponentData
open Profile Tube Reconstruction JointVacuum Multi
open Fields (Index Args basis)
open TensorLabels (Space labels component)
open Wightman.Multiplet (phase_ne)

variable {Tag : Type} {r : Tag → ℕ} {n : ℕ} {D B : Kernels r}

lemma positive_shift (z : Points n) :
    ∃ a : Four, (fun i => z i + a) ∈ Tube.positive n := by
  obtain ⟨t,ht⟩ := (finite_range (fun i => -(z i).1)).bddAbove
  refine ⟨(t+1,0),fun i => ?_⟩
  have hl : -(z i).1 ≤ t := ht (mem_range_self (f := fun i => -(z i).1) i)
  change 0 < (z i).1 + (t+1)
  linarith

lemma open_chamber_patch {V : Set (Points n)} (hv : IsOpen V) (hn : V.Nonempty) :
    ∃ (p : Equiv.Perm (Fin n)) (v : Four) (x : Points n), x ∈ chamber n ∧
      ∀ᶠ y in 𝓝 x, (fun k => y (p k) + v) ∈ V := by
  obtain ⟨z,hz⟩ := hn
  obtain ⟨a,ha⟩ := positive_shift z
  let w : Points n := fun i => z i + a
  have ht : Tendsto (fun t => fun k => stagger w t k + -a)
      (𝓝[>] 0) (𝓝 z) := by
    have hc : Continuous (fun u : Points n => fun k => u k + -a) :=
      continuous_pi fun k => (continuous_apply k).add continuous_const
    have he : (fun k => w k + -a) = z := by funext k; simp [w]
    have hh := (hc.tendsto w).comp (stagger_tendsto w)
    rw [he] at hh
    exact hh
  obtain ⟨t,ht',p,hp⟩ := ((ht.eventually (hv.eventually_mem hz)).and
    (stagger_strict ha)).exists
  refine ⟨p.symm,-a,stagger w t ∘ p,hp,?_⟩
  have hc : Continuous (fun y : Points n => fun k => y (p.symm k) + -a) :=
    continuous_pi fun k => (continuous_apply _).add continuous_const
  apply hc.continuousAt.eventually
  apply hv.eventually_mem
  simpa only [comp_apply,Equiv.apply_symm_apply] using! ht'

namespace WightmanAxioms
variable (h : WightmanAxioms D)

theorem euclidean_basis (i : Fin n → Index r) {x : Points n} (hx : x ∈ chamber n) :
    h.schwinger (basis ∘ i) x =
      (∏ k, Wightman.Multiplet.phase (i k)) * euclidean (D i) x := by
  rw [schwinger,h.fields.schwinger_time (TensorExample.translations h.words) _ hx,h.reading]
  have he : wickLabels (basis ∘ i) =
      fun k => Wightman.Multiplet.phase (i k) • (component ∘ i) k :=
    funext fun k => h.fields.label_basis (i k)
  let T := extend (fun j : Fin n → Index r => D j)
  have hb : T (component ∘ i) = D i := extend_component _ i
  rw [laplace,he]
  change T (fun k => Wightman.Multiplet.phase (i k) • (component ∘ i) k) _ = _
  rw [T.map_smul_univ,hb,smul_apply,smul_eq_mul,
    euclidean,QFT.value,relative_apply]
  rfl

theorem basis_injective (k : WightmanAxioms B) (i : Fin n → Index r)
    {x : Points n} (hx : x ∈ chamber n)
    (he : h.schwinger (basis ∘ i) =ᶠ[𝓝 x] k.schwinger (basis ∘ i)) : D i = B i := by
  apply germ_injective (h.tails i) (k.tails i) hx
  filter_upwards [he,(chamber_open n).eventually_mem hx] with y hy hy'
  rw [h.euclidean_basis i hy',k.euclidean_basis i hy'] at hy
  exact mul_left_cancel₀ (Finset.prod_ne_zero_iff.mpr fun _ _ => phase_ne _) hy

lemma moved_basis (i : Fin n → Index r) (p : Equiv.Perm (Fin n)) (v : Four)
    {y : Points n} (hy : Injective y) :
    h.schwinger (basis ∘ (i ∘ p)) (fun j => y (p j) + v) = h.schwinger (basis ∘ i) y :=
  (h.translation _ (hy.comp p.injective) v).trans (h.permutation (basis ∘ i) p y)

theorem open_basis (k : WightmanAxioms B) {V : Set (Points n)}
    (hv : IsOpen V) (hn : V.Nonempty)
    (he : ∀ (i : Fin n → Index r) (x : Points n), x ∈ V → Injective x →
      h.schwinger (basis ∘ i) x = k.schwinger (basis ∘ i) x) (i : Fin n → Index r) :
    D i = B i := by
  obtain ⟨p,v,x,hx,hm⟩ := open_chamber_patch hv hn
  apply h.basis_injective k i hx
  filter_upwards [hm,(chamber_open n).eventually_mem hx] with y hy hy'
  have hi := chamber_injective hy'
  rw [← h.moved_basis i p v hi,← k.moved_basis i p v hi]
  exact he _ _ hy fun a b e => p.injective (hi (add_right_cancel e))

theorem open_determination (k : WightmanAxioms B)
    (he : ∀ n, ∃ V : Set (Points n), IsOpen V ∧ V.Nonempty ∧
      ∀ (i : Fin n → Index r) (x : Points n), x ∈ V → Injective x →
      h.schwinger (basis ∘ i) x = k.schwinger (basis ∘ i) x) : @D = @B := by
  funext n i
  obtain ⟨V,hv,hn,he'⟩ := he n
  exact h.open_basis k hv hn he' i

end WightmanAxioms
end TensorWightman.QFT.ComponentData
