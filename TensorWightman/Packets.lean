module

public import TensorWightman.Frequency

@[expose] public section

/-!
# From the joint spectrum to translation coefficients

The right packet is translated as a whole. In individual momenta
the multiplier is the positive exponential of its total momentum.
The support argument applies before any restriction to products.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT.JointVacuum
open Profile Tube Wightman Reconstruction
open Corr (SpaceTest)
open Last (wave mom pos futureSet)
open Last.Bochner (SpectralZero)
open Lists (Cut)

variable {L : Type} {n m d : ℕ}

lemma wave_character (x : H4) (p : Four) :
    wave x (mom.symm p) = character (pos.symm x) p := by
  have he := Last.pairing (pos.symm x) (mom.symm p)
  rw [pos.apply_symm_apply,mom.apply_symm_apply] at he
  rw [wave,character,he]

lemma transform_shift (x : H4) (f : SpaceTest) (p : Four) :
    transform (shiftTest x f) p = character (pos.symm x) p * transform f p := by
  have h (y : H4) : original (shiftTest x f) (y + coords (pos.symm x)) = original f y := by
    rw [original_apply,original_apply,map_add,shift_value]
    have he : ordered.symm (coords (pos.symm x)) = x := ordered.symm_apply_apply x
    rw [he,add_sub_cancel_right]
  exact Corr.transform_translate _ h p

lemma oscillate_elementary (x : H4) (f : Fin n → SpaceTest) :
    oscillate (total n) (elementary f) x = elementary (shiftTest x ∘ f) := by
  apply SchwartzMap.ext
  intro p
  simp only [oscillate_apply,total_apply,wave_character,System.sum_phase,elementary_apply,
    comp_apply,transform_shift,Finset.prod_mul_distrib]

lemma shift_wordAt (x : H4) (i : Fin n → L) (f : Fin n → SpaceTest) :
    shiftWord x (wordAt i f) = wordAt i (shiftTest x ∘ f) := by
  simp only [shiftWord,wordAt,List.map_ofFn,comp_def]

def Packet.move (b : Packet L) (x : H4) : Packet L :=
  ⟨b.size,b.labels,oscillate (total b.size) b.test x⟩

lemma packet_shift (l : Words L) (x : H4) :
    packet (shiftWord x l) = (packet l).move x := by
  have h {n : ℕ} (i : Fin n → L) (f : Fin n → SpaceTest) :
      packet (shiftWord x (wordAt i f)) = (packet (wordAt i f)).move x := by
    rw [shift_wordAt,packet_wordAt,packet_wordAt,Packet.move]
    simp only [oscillate_elementary]
  have he := h (fun k => (l.get k).1) (fun k => (l.get k).2)
  simpa only [word_get] using! he

lemma glued_move (D : Cut n m d) (F : RawTest n) (G : RawTest m) (x : H4) :
    System.glued D F (oscillate (total m) G x) =
      oscillate (rightFrequency D) (System.glued D F G) x := by
  apply SchwartzMap.ext
  intro p
  rw [System.glued_apply,oscillate_apply,oscillate_apply,System.glued_apply,mul_left_comm]
  rfl

variable [AddCommGroup L] [Module ℂ L]

namespace Family
variable (J : Family L)

/-- Compact tests outside the forward suffix cone suffice. No exact
zero-total-momentum restriction is assumed here. -/
def Spectrum : Prop := ∀ {n : ℕ} (i : Fin n → L),
  Carriers.OnCompact (forwardCone n) (J.K i)

def coefficient (a b : Packet L) (x : H4) := pairing J.K J.A a (b.move x)

lemma coefficient_words (l r : Words L) :
    J.words.coefficient l r = J.coefficient (packet l) (packet r) := by
  funext x
  rw [coefficient,← packet_shift,pairing_packet]
  rfl

theorem packet_spectrum (h : J.Spectrum) (a b : Packet L) :
    SpectralZero (J.coefficient a b) futureSetᶜ := by
  let D := Cut.atLength a.size b.size
  have he : J.coefficient a b =
      fun x => J.K (D.join (J.A ∘ a.labels) b.labels)
        (oscillate (rightFrequency D) (System.glued D a.test b.test) x) := by
    funext x
    rw [← glued_move]
    rfl
  rw [he]
  exact spectral_of_support _ (forwardCone_closed _) (h _) (rightFrequency_future D) _

/-- Every pair of words has positive translation spectrum. -/
theorem forward (h : J.Spectrum) (l r : Words L) :
    SpectralZero (J.words.coefficient l r) futureSetᶜ := by
  rw [J.coefficient_words]
  exact J.packet_spectrum h _ _

end Family
end TensorWightman.QFT.JointVacuum
