module

public import TensorWightman.CountableSchwartz

@[expose] public section

/-!
# A countable test for all mixed Gram matrices

The packet samples use a separate dense sequence for each arity.
A probe uses finitely many such samples and Gaussian rational
coefficients. Joint continuity of the pairing controls its diagonal.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT
open Profile Tube Reconstruction JointVacuum Wightman
open Fields (Index)

namespace JointVacuum

lemma cross_continuous {n m d : ℕ} (C : Lists.Cut n m d) :
    Continuous (fun p : JointTest n × JointTest m => cross C p.1 p.2) :=
  (assemble C).continuous.comp (Tests.tensor_cont.comp
    ((System.sharp.continuous.comp ((coordinates n).continuous.comp continuous_fst)).prodMk
      ((coordinates m).continuous.comp continuous_snd)))

end JointVacuum

namespace ComponentData.Testing
variable {Tag : Type} {r : Tag → ℕ} {n m : ℕ}

abbrev Codes (r : Tag → ℕ) := Σ k : ℕ, (Fin k → Index r) × ℕ

def decode (q : Codes r) : TestPacket r := ⟨q.1,q.2.1,test q.1 q.2.2⟩

theorem tests_approximate (F : JointTest n) :
    ∃ s : ℕ → ℕ, Tendsto (fun j => test n (s j)) atTop (𝓝 F) := by
  obtain ⟨s,hs,ht⟩ := mem_closure_iff_seq_limit.mp (tests_dense n F)
  choose q hq using hs
  exact ⟨q,by rwa [show (fun j => test n (q j)) = s from funext hq]⟩

variable (D : Kernels r)

lemma mixed_continuous (i : Fin n → Index r) (j : Fin m → Index r) :
    Continuous (fun p : JointTest n × JointTest m => mixed D ⟨n,i,p.1⟩ ⟨m,j,p.2⟩) :=
  (D ((Lists.Cut.atLength n m).join i j)).continuous.comp (cross_continuous (Lists.Cut.atLength n m))

lemma mixed_limit (a b : TestPacket r) {q t : ℕ → ℕ}
    (ha : Tendsto (fun k => test a.size (q k)) atTop (𝓝 a.test))
    (hb : Tendsto (fun k => test b.size (t k)) atTop (𝓝 b.test)) :
    Tendsto (fun k => mixed D (decode ⟨a.size,a.labels,q k⟩)
      (decode ⟨b.size,b.labels,t k⟩)) atTop (𝓝 (mixed D a b)) := by
  obtain ⟨n,i,F⟩ := a
  obtain ⟨m,j,G⟩ := b
  change Tendsto (fun k => test n (q k)) atTop (𝓝 F) at ha
  change Tendsto (fun k => test m (t k)) atTop (𝓝 G) at hb
  have hl := ((mixed_continuous D i j).tendsto (F,G)).comp (ha.prodMk_nhds hb)
  simp only [comp_def] at hl
  change Tendsto (fun k => mixed D ⟨n,i,test n (q k)⟩ ⟨m,j,test m (t k)⟩)
    atTop (𝓝 (mixed D ⟨n,i,F⟩ ⟨m,j,G⟩))
  exact hl

def positive (a : Probe (Codes r)) :=
  checkProbe (fun i j => mixed D (decode i) (decode j)) a

theorem positive_iff :
    (∀ a, positive D a) ↔ KernelPositive (mixed D) := by
  let K := fun i j : Codes r => mixed D (decode i) (decode j)
  change (∀ a, checkProbe K a) ↔ _
  rw [← matrix_countable]
  refine ⟨fun h => ?_,fun h => (matrix_iff K).mpr (h.pull decode)⟩
  apply (matrix_iff _).mp
  intro I s a c
  choose q hq using fun i => tests_approximate (a i).test
  let A (k : ℕ) (i : I) : Codes r := ⟨(a i).size,(a i).labels,q i k⟩
  let f (k : ℕ) := ∑ i ∈ s, ∑ j ∈ s, conj (c i) * c j * K (A k i) (A k j)
  let z := ∑ i ∈ s, ∑ j ∈ s, conj (c i) * c j * mixed D (a i) (a j)
  have ht : Tendsto f atTop (𝓝 z) := by
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      Tendsto.const_mul _ ?_
    exact mixed_limit D (a i) (a j) (q := q i) (t := q j) (hq i) (hq j)
  have hz : Nonnegative z := by
    refine nonnegative_closed.mem_of_tendsto ht (Eventually.of_forall fun k => ?_)
    obtain ⟨b,hb,he⟩ := h s (A k) c
    change Nonnegative (f k)
    rw [show f k = (b : ℂ) from he,Nonnegative,Complex.ofReal_re,Complex.ofReal_im]
    exact ⟨hb,rfl⟩
  exact ⟨z.re,hz.1,Complex.ext rfl hz.2⟩

end ComponentData.Testing
end TensorWightman.QFT
