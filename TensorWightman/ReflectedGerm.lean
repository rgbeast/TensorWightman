module

public import TensorWightman.VacuumSlice
public import TensorWightman.EuclideanStates

@[expose] public section

/-!
# Uniqueness from a reflected pair of windows

In absolute coordinates, time reflection on the left block followed by
concatenation is a homeomorphism. Passing to increments fixes the first
increment and would lose one four-vector. Common translation invariance
recovers the missing directions before analytic continuation. The proof
is for one distribution, works for every cut, and includes empty blocks.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

namespace TensorWightman.QFT
open Profile Tube Multi JointVacuum
open Lists (Cut)
open EuclideanStates (Window)
open ComponentData (RationalPoints embed sample_sequence)

variable {n m l : ℕ}

namespace Lists.Cut

def reflectJoin (D : Cut n m l) : Points n × Points m ≃ₜ Points l where
  toFun p := D.join (Corr.rt ∘ p.1) p.2
  invFun z := (Corr.rt ∘ (D.pieces z).1,(D.pieces z).2)
  left_inv p := by
    dsimp only
    rw [D.pieces_join]
    exact Prod.ext (funext fun _ => rt_twice _) rfl
  right_inv z := by
    have h : Corr.rt ∘ (Corr.rt ∘ (D.pieces z).1) = (D.pieces z).1 :=
      funext fun _ => rt_twice _
    dsimp only
    rw [h,D.join_pieces]
  continuous_toFun := D.split.symm.continuous.comp
    (((rt_cont n).comp continuous_fst).prodMk continuous_snd)
  continuous_invFun := ((rt_cont n).comp D.split.continuous.fst).prodMk
    D.split.continuous.snd

lemma reflectJoin_gaps (D : Cut n m l) (x : Points n) (y : Points m) :
    Multi.gaps unitTime (D.reflectJoin (x,y)) = D.fuse (delta n x) (delta m y) :=
  seam D x y

lemma reflectJoin_ordered (D : Cut n m l) {x : Points n} {y : Points m}
    (hx : x ∈ chamber n) (hy : y ∈ chamber m) : ordered (D.reflectJoin (x,y)) := by
  rw [← gaps_positive (a := unitTime) zero_lt_one,D.reflectJoin_gaps]
  exact D.fuse_positive hx hy

end Lists.Cut

namespace JointVacuum
variable {T U : Functional l}

/-- The Euclidean function on arbitrary strictly time-ordered points.
Its first increment is set to a fixed unit of positive time. -/
def anchored (T : Functional l) (z : Points l) :=
  QFT.value (relative T) (gaps unitTime z)

lemma anchored_continuousAt (T : Functional l) {z : Points l} (hz : ordered z) :
    ContinuousAt (anchored T) z := by
  have hg : Continuous (fun x : Points l => gaps unitTime x) :=
    continuous_const.add (rel l).continuous
  exact (Pair.ordered_analytic (relative T) _ ((gaps_positive
    (a := unitTime) zero_lt_one).mpr hz)).continuousAt.comp hg.continuousAt

lemma shift_to_chamber {z : Points l} (hz : ordered z) :
    ∃ a : Four, (fun i => z i + a) ∈ chamber l := by
  suffices ∃ a : Four, delta l (fun i => z i + a) = gaps unitTime z by
    obtain ⟨a,ha⟩ := this
    exact ⟨a,show delta l (fun i => z i + a) ∈ Tube.positive l by
      rw [ha]
      exact (gaps_positive (a := unitTime) zero_lt_one).mpr hz⟩
  cases l with
  | zero => exact ⟨0,Subsingleton.elim _ _⟩
  | succ l =>
    refine ⟨unitTime - z 0,?_⟩
    rw [delta_first,add_sub_cancel,gaps_shift]

theorem anchored_germ_injective (it : ShiftInvariant T) (iu : ShiftInvariant U)
    (ht : TailSupport T) (hu : TailSupport U) {z : Points l} (hz : ordered z)
    (he : anchored T =ᶠ[𝓝 z] anchored U) : T = U := by
  obtain ⟨a,ha⟩ := shift_to_chamber hz
  let x : Points l := fun i => z i + a
  let back : Points l → Points l := fun p i => p i + -a
  have hb : Tendsto back (𝓝 x) (𝓝 z) := by
    have h : Continuous back := continuous_pi fun i => (continuous_apply i).add continuous_const
    have e : back x = z := funext fun _ => add_neg_cancel_right _ _
    exact e ▸ h.tendsto x
  apply germ_injective ht hu ha
  filter_upwards [he.comp_tendsto hb,(chamber_open l).eventually_mem ha] with p hp hm
  change QFT.value (relative T) (gaps unitTime (fun i => p i + -a)) =
    QFT.value (relative U) (gaps unitTime (fun i => p i + -a)) at hp
  rw [gaps_shift] at hp
  rw [it.anchor ht hm,iu.anchor hu hm]
  exact hp

/-- A single pair of open windows and one cut determine a translation
invariant distribution with forward suffix spectrum. -/
theorem reflected_injective (D : Cut n m l) (V : Window n) (W : Window m)
    (it : ShiftInvariant T) (iu : ShiftInvariant U) (ht : TailSupport T) (hu : TailSupport U)
    (he : ∀ q : RationalPoints n, embed q ∈ V.region →
      ∀ p : RationalPoints m, embed p ∈ W.region →
      QFT.value (relative T) (D.fuse (delta n (embed q)) (delta m (embed p))) =
      QFT.value (relative U) (D.fuse (delta n (embed q)) (delta m (embed p)))) :
    T = U := by
  have hwin : EqOn (anchored T) (anchored U) (D.reflectJoin '' (V.region ×ˢ W.region)) := by
    rintro _ ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
    have hz := D.reflectJoin_ordered (V.inside hx) (W.inside hy)
    obtain ⟨q,hq⟩ := sample_sequence x
    obtain ⟨p,hp⟩ := sample_sequence y
    have hxy := (D.reflectJoin.continuous.tendsto (x,y)).comp (hq.prodMk_nhds hp)
    have hT := (anchored_continuousAt T hz).tendsto.comp hxy
    have hU := (anchored_continuousAt U hz).tendsto.comp hxy
    refine tendsto_nhds_unique (hT.congr' ?_) hU
    filter_upwards [hq.eventually (V.isOpen.eventually_mem hx),
      hp.eventually (W.isOpen.eventually_mem hy)] with j hj hk
    change anchored T (D.reflectJoin (embed (q j),embed (p j))) =
      anchored U (D.reflectJoin (embed (q j),embed (p j)))
    rw [anchored,anchored,D.reflectJoin_gaps]
    exact he (q j) hj (p j) hk
  obtain ⟨x,hx⟩ := V.nonempty
  obtain ⟨y,hy⟩ := W.nonempty
  apply anchored_germ_injective it iu ht hu (D.reflectJoin_ordered (V.inside hx) (W.inside hy))
  have ho := D.reflectJoin.isOpenMap _ (V.isOpen.prod W.isOpen)
  exact (ho.eventually_mem (mem_image_of_mem D.reflectJoin
    (show (x,y) ∈ V.region ×ˢ W.region from ⟨hx,hy⟩))).mono (fun _ h => hwin h)

end JointVacuum
end TensorWightman.QFT
