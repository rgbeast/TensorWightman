module

public import TensorWightman.ReflectedSpan

@[expose] public section

/-!
# A common linear estimator for a bounded class of theories

For each joint test the coefficients are independent of the chosen
theory. Only the specified degree pairs are read. The existence
argument does not give an algorithm or a conditioning estimate.
-/

noncomputable section
open Set Function Filter Topology
open scoped Real

namespace TensorWightman.QFT.ComponentData
open Profile Tube Multi JointVacuum EuclideanStates Reconstruction
open Fields (Index)
open Lists (Cut)

variable {Tag I : Type} {r : Tag → ℕ} {A : I → Kernels r} {D : Kernels r}
    {V : Windows (Index r)} {R : ℕ → ℕ → Prop} {d l n m : ℕ} {ε : ℝ}

abbrev Reading (V : Windows (Index r)) (R : ℕ → ℕ → Prop) :=
  {p : Sample V × Sample V // R p.1.1 p.2.1}

def reading (D : Kernels r) (p : Reading V R) := reflectionEntry D p.val.1 p.val.2

def estimate {X : Type} (c : X →₀ ℂ) (g : X → ℂ) : ℂ := c.sum (fun p z => z * g p)

lemma estimate_lift (V : Windows (Index r)) (hr : R n m)
    (i : Fin n → Index r) (j : Fin m → Index r)
    (u : ((V i).Nodes × (V j).Nodes) →₀ ℂ) :
    ∃ c : Reading V R →₀ ℂ, ∀ D : Kernels r, estimate c (reading D) =
      ∑ p ∈ u.support, u p * D ((Cut.atLength n m).join i j)
        (reflectedTest (Cut.atLength n m) (V i) (V j) p) := by
  let f : (V i).Nodes × (V j).Nodes → Reading V R :=
    fun p => ⟨(⟨n,i,p.1⟩,⟨m,j,p.2⟩),hr⟩
  let a := reflectionPhase i j
  refine ⟨Finsupp.mapDomain f (a⁻¹ • u),fun D => ?_⟩
  rw [estimate,Finsupp.sum_mapDomain_index (h := fun p z => z * reading D p)
    (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
    Finsupp.sum_smul_index (h := fun p z => z * reading D (f p)) (fun _ => zero_mul _),Finsupp.sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [reading,reflectionEntry_eq]
  change a⁻¹ * u p * (a * _) = _
  rw [mul_comm a⁻¹,mul_assoc,inv_mul_cancel_left₀ (reflectionPhase_ne i j)]
  rfl

theorem ProductBoundsThrough.estimate (hb : ProductBoundsThrough A d)
    (hs : ∀ a, SpectralThrough (A a) d) (V : Windows (Index r))
    (hc : CoversOrders R d) (hl : l ≤ d) (p : Fin l → Index r) (F : JointTest l)
    (hε : 0 < ε) :
    ∃ c : Reading V R →₀ ℂ, ∀ a,
      dist (A a p F) (ComponentData.estimate c (reading (A a))) < ε := by
  obtain ⟨n,m,rfl,hr⟩ := hc l hl
  let C := Cut.atLength n m
  obtain ⟨i,j,rfl⟩ := C.join_onto p
  obtain ⟨u,hu⟩ := reflected_approximation C (V i) (V j) (fun a => A a (C.join i j))
    (fun a => (hs a).invariant hl _) (fun a => ((hs a).spectrum hl _).tails)
    (hb hl _) F hε
  obtain ⟨c,he⟩ := estimate_lift V hr i j u
  refine ⟨c,fun a => ?_⟩
  rw [dist_eq_norm,he]
  exact hu a

def Capped (D : Kernels r) (d : ℕ) (B : ComponentList r → ℝ) : Prop :=
  Truncated D (2*d) ∧ ∀ l : ComponentList r, l.length ≤ d →
    (read D (adjointList l ++ l)).re ≤ B l

abbrev ClassOf (d : ℕ) (B : ComponentList r → ℝ) := {D : Kernels r // Capped D d B}

theorem capped_bounds (d : ℕ) (B : ComponentList r → ℝ) :
    ProductBoundsThrough (fun a : ClassOf d B => a.val) (2*d) :=
  (truncated_bounds_iff (fun a => a.property.1)).mp
    (fun l hl => ⟨B l,fun a => a.property.2 l hl⟩)

theorem capped_estimate (B : ComponentList r → ℝ) (V : Windows (Index r))
    (hc : CoversOrders R (2*d)) (p : TestPacket r) (hp : p.size ≤ 2*d) (hε : 0 < ε) :
    ∃ c : Reading V R →₀ ℂ, ∀ D : Kernels r, Capped D d B →
      dist (packetEval D p) (estimate c (reading D)) < ε := by
  obtain ⟨c,hc⟩ := ProductBoundsThrough.estimate (capped_bounds d B)
    (fun a => a.property.1.spectral) V hc hp p.labels p.test hε
  exact ⟨c,fun D h => hc ⟨D,h⟩⟩

end TensorWightman.QFT.ComponentData
