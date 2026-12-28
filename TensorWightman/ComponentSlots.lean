module

public import TensorWightman.ComponentExtension

@[expose] public section

/-!
# Operations on component labels

A cut sends each slot of either input to exactly one slot of the
combined tuple. This keeps track of the left reversal without
arithmetic on casts of `Fin` indices.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.ComponentData
open Fields (Index)
open TensorLabels (Space component)
open Lists (Cut)

variable {I E F : Type} {n m d : ℕ} {Tag : Type} {r : Tag → ℕ}

theorem update_right (D : Cut n m d) (x : Fin n → I) (y : Fin m → I) (j : Fin m) :
    ∃ k, ∀ v, D.join x (update y j v) = update (D.join x y) k v := by
  induction D with
  | start m => exact ⟨j,fun _ => rfl⟩
  | step C ih =>
    obtain ⟨k,h⟩ := ih (Fin.tail x) (Fin.cons (x 0) y) j.succ
    refine ⟨k,fun v => ?_⟩
    rw [Cut.join,Cut.join,Fin.cons_update,h]

theorem update_left (D : Cut n m d) (x : Fin n → I) (y : Fin m → I) (j : Fin n) :
    ∃ k, ∀ v, D.join (update x j v) y = update (D.join x y) k v := by
  induction D with
  | start m => exact Fin.elim0 j
  | step C ih =>
    refine Fin.cases ?_ (fun z => ?_) j
    · obtain ⟨k,h⟩ := update_right C (Fin.tail x) (Fin.cons (x 0) y) 0
      refine ⟨k,fun v => ?_⟩
      rw [Cut.join,Cut.join,Fin.tail_update_zero,update_self,← h,Fin.update_cons_zero]
    · obtain ⟨k,h⟩ := ih (Fin.tail x) (Fin.cons (x 0) y) z
      refine ⟨k,fun v => ?_⟩
      rw [Cut.join,Cut.join,Fin.tail_update_succ,update_of_ne (Ne.symm z.succ_ne_zero),h]

namespace Slots
variable [AddCommMonoid E] [Module ℂ E] [AddCommMonoid F] [Module ℂ F]
    {σ : ℂ →+* ℂ} {B : (Fin n → Space r) → E}

lemma post (h : Slots σ B) (T : E →ₗ[ℂ] F) :
    Slots σ (fun u => T (B u)) := by
  intro u j
  obtain ⟨b,hb⟩ := h u j
  exact ⟨T.comp b,fun v => congrArg T (hb v)⟩

lemma post_star (h : Slots (RingHom.id ℂ) B) (T : E →ₛₗ[starRingEnd ℂ] F) :
    Slots (starRingEnd ℂ) (fun u => T (B u)) := by
  intro u j
  obtain ⟨b,hb⟩ := h u j
  exact ⟨T.comp b,fun v => congrArg T (hb v)⟩

lemma pre (h : Slots (RingHom.id ℂ) B) (T : Space r →ₛₗ[σ] Space r) :
    Slots σ (fun u => B (T ∘ u)) := by
  intro u j
  obtain ⟨b,hb⟩ := h (T ∘ u) j
  refine ⟨b.comp T,fun v => ?_⟩
  dsimp only
  rw [comp_update,hb]
  rfl

lemma permute (h : Slots σ B) (p : Equiv.Perm (Fin n)) :
    Slots σ (fun u => B (u ∘ p)) := by
  intro u j
  obtain ⟨b,hb⟩ := h (u ∘ p) (p.symm j)
  refine ⟨b,fun v => ?_⟩
  dsimp only
  rw [update_comp_equiv,hb]

lemma left {A : (Fin d → Space r) → E} (h : Slots σ A)
    (D : Cut n m d) (y : Fin m → Space r) : Slots σ (fun x => A (D.join x y)) := by
  intro u j
  obtain ⟨k,hk⟩ := update_left D u y j
  obtain ⟨b,hb⟩ := h (D.join u y) k
  refine ⟨b,fun v => ?_⟩
  dsimp only
  rw [hk,hb]

lemma right {A : (Fin d → Space r) → E} (h : Slots σ A)
    (D : Cut n m d) (x : Fin n → Space r) : Slots σ (fun y => A (D.join x y)) := by
  intro u j
  obtain ⟨k,hk⟩ := update_right D x u j
  obtain ⟨b,hb⟩ := h (D.join x u) k
  refine ⟨b,fun v => ?_⟩
  dsimp only
  rw [hk,hb]

lemma vanish (h : Slots σ B) (hb : ∀ i, B (component ∘ i) = 0) (u) : B u = 0 :=
  h.ext (D := fun _ => 0) (fun _ _ => ⟨0,fun _ => rfl⟩) hb u

lemma limit {A : I → (Fin n → Space r) → ℂ} {b : (Fin n → Space r) → ℂ}
    {l : Filter I} (h : ∀ j, Slots σ (A j)) (hb : Slots σ b)
    (ht : ∀ i, Tendsto (fun j => A j (component ∘ i)) l (𝓝 (b (component ∘ i))))
    (u) : Tendsto (fun j => A j u) l (𝓝 (b u)) := by
  refine all_labels (P := fun v => Tendsto (fun j => A j v) l (𝓝 (b v))) ht ?_ u
  intro w k hw v
  obtain ⟨g,hg⟩ := hb w k
  choose G hG using fun j => h j w k
  simp_rw [hG,hg] at hw ⊢
  have hv : v ∈ Submodule.span ℂ (range (component (r := r))) :=
    (TensorLabels.span r).symm ▸ Submodule.mem_top
  refine TensorWightman.span_induction
    (p := fun x => Tendsto (fun j => G j x) l (𝓝 (g x))) hv ?_ ?_ ?_ ?_
  · rintro _ ⟨i,rfl⟩
    exact hw i
  · simp only [map_zero]
    exact tendsto_const_nhds
  · intro x y hx hy
    simp only [map_add]
    exact hx.add hy
  · intro c x hx
    simp only [map_smulₛₗ]
    exact tendsto_const_nhds.smul hx

end Slots
end TensorWightman.QFT.ComponentData
