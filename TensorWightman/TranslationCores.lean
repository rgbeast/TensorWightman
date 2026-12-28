module

public import TensorWightman.InvariantCore
public import TensorWightman.SchwartzRate
public import TensorWightman.PacketEquivalence

@[expose] public section

/-!
# Polynomial and packet cores for translations

Every joint packet is differentiable along every spacetime translation.
All translation generators preserve the joint packet domain. Both the
polynomial domain and the packet domain are cores for each generator.
These conclusions are independent of the choice of initial field domain.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT
open Profile Tube Reconstruction JointVacuum
open ComponentData (ComponentList TestPacket)
open Fields (Index)
open Corr (SpaceTest)

variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}

def ComponentData.packetRate (v : H4) (a : TestPacket r) : TestPacket r :=
  ⟨a.size,a.labels,rate (fun _ => v) a.test⟩

namespace OperatorTheory.System
open ComponentData (packetRate)
variable (X : System r)

lemma packet_translation (a : TestPacket r) (x : H4) :
    X.S.data.M.shift x (X.packet a) =
      X.joint X.Ω a.labels (translate a.size x a.test) := by
  rw [packet,X.joint_vacuum]
  exact (X.matches_kernels.represents.realizes X.axioms).state_translate x _ a.test

theorem packet_rate (a : TestPacket r) (v : H4) :
    HasDerivAt (fun t : ℝ => X.S.data.M.shift (t • v) (X.packet a))
      (X.packet (packetRate v a)) 0 := by
  simp_rw [X.packet_translation]
  have hd := strong_rate a.test (fun _ => v) (X.joint X.Ω a.labels) 0
  have hz (F : JointTest a.size) : translateTest 0 F = F :=
    SchwartzMap.ext fun x => by rw [translateTest_apply,sub_zero]
  rw [zero_smul,hz] at hd
  exact hd

theorem generator_packet (v : H4) (a : TestPacket r) :
    (X.packet a,(-Complex.I) • X.packet (packetRate v a)) ∈ (X.S.data.generator v).graph := by
  rw [X.S.data.generator_graph,smul_smul,mul_neg,Complex.I_mul_I,neg_neg,one_smul]
  exact X.packet_rate a v

theorem generator_stable (v : H4) {x : X.E} (hx : x ∈ X.borchers) :
    ∃ y ∈ X.borchers, (x,y) ∈ (X.S.data.generator v).graph := by
  let P := (X.S.data.generator v).graph
  refine TensorWightman.span_induction (p := fun x => ∃ y ∈ X.borchers, (x,y) ∈ P)
    hx ?_ ⟨0,X.borchers.zero_mem,P.zero_mem⟩ ?_ ?_
  · rintro _ ⟨a,rfl⟩
    exact ⟨_,X.borchers.smul_mem _ (X.packet_mem _),X.generator_packet v a⟩
  · rintro _ _ ⟨y,hy,hy'⟩ ⟨z,hz,hz'⟩
    exact ⟨y+z,X.borchers.add_mem hy hz,P.add_mem hy' hz'⟩
  · rintro c _ ⟨y,hy,hy'⟩
    exact ⟨c • y,X.borchers.smul_mem c hy,P.smul_mem c hy'⟩

theorem in_generator (v : H4) : X.borchers ≤ (X.S.data.generator v).domain := by
  intro x hx
  obtain ⟨y,_,hy⟩ := X.generator_stable v hx
  exact LinearPMap.mem_domain_of_mem_graph hy

theorem packet_core (v : H4) : (X.S.data.generator v).HasCore X.borchers :=
  (X.S.data.along v).invariant_core X.borchers_dense (X.in_generator v)
    (fun t => X.borchers_invariant (Frame.move (t • v)))

theorem polynomial_core (v : H4) : (X.S.data.generator v).HasCore X.core :=
  (X.S.data.along v).invariant_core (show Dense (X.core : Set X.E) from X.cyclic)
    (X.core_borchers.trans (X.in_generator v))
    (fun t _ h => X.core_move (Frame.move (t • v)) h)

theorem energy_core : X.S.data.hamiltonian.HasCore X.core :=
  X.polynomial_core Last.Data.timeAxis

/-- Every finite sequence of translation generators can act on any packet vector. -/
def differentiated (v : H4) : X.borchers →ₗ[ℂ] X.borchers :=
  let T := (X.S.data.generator v).toFun.comp (Submodule.inclusion (X.in_generator v))
  T.codRestrict X.borchers fun x => by
    obtain ⟨y,hy,hg⟩ := X.generator_stable v x.2
    have he : T x = y := (X.S.data.generator v).mem_graph_snd_inj
      ((X.S.data.generator v).mem_graph ⟨x,X.in_generator v x.2⟩) hg rfl
    exact he.symm ▸ hy

theorem differentiated_graph (v : H4) (x : X.borchers) :
    ((x : X.E),(X.differentiated v x : X.E)) ∈ (X.S.data.generator v).graph :=
  (X.S.data.generator v).mem_graph ⟨x,X.in_generator v x.2⟩

theorem differentiated_state (v : H4) (a : TestPacket r) :
    X.differentiated v (X.state a) = (-Complex.I) • X.state (packetRate v a) :=
  Subtype.ext ((X.S.data.generator v).mem_graph_snd_inj
    (X.differentiated_graph v (X.state a)) (X.generator_packet v a) rfl)

end OperatorTheory.System
end TensorWightman.QFT
