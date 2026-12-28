module

public import TensorWightman.RealSlice
public import TensorWightman.ForwardSamples

@[expose] public section

/-!
# Uniqueness from a pair of Wick windows

The reflected Euclidean points of a single cut form a uniqueness
set for arbitrary holomorphic functions on the difference tube.
The argument includes either empty block and the degree-zero case.
-/

noncomputable section
open Set Function Filter Topology
open scoped Real

namespace TensorWightman.QFT.Forward
open Profile Tube Multi JointVacuum EuclideanStates
open Lists (Cut)
open ComponentData (RationalPoints embed sample_sequence)

variable {n m l : ℕ} {G H : ComplexPoints l → ℂ}

def wickLinear (l : ℕ) : Points l →ₗ[ℝ] ComplexPoints l where
  toFun := wick
  map_add' x y := by
    funext i
    simp only [Pi.add_apply,wick_apply]
    funext μ
    fin_cases μ <;> simp [wickPoint,mul_add]
  map_smul' t x := by
    funext i
    simp only [RingHom.id_apply,Pi.smul_apply,wick_apply]
    funext μ
    fin_cases μ <;> simp [wickPoint,Complex.real_smul]
    ring

lemma wick_continuous (l : ℕ) : Continuous (@wick l) :=
  (wickLinear l).continuous_of_finiteDimensional

lemma wick_span (z : ComplexPoints l) : ∃ a b : Points l, wick a + Complex.I • wick b = z := by
  let a : Points l := fun i => ((z i 0).im, (z i 1).re, (z i 2).re, (z i 3).re)
  let b : Points l := fun i => (-(z i 0).re, (z i 1).im, (z i 2).im, (z i 3).im)
  refine ⟨a,b,?_⟩
  funext i
  simp only [Pi.add_apply,Pi.smul_apply,wick_apply]
  funext μ
  fin_cases μ <;> apply Complex.ext <;> simp [a,b,wickPoint]

theorem wick_unique {J : Set (Fin l)} (h : DifferentiableOn ℂ G (domain J))
    (k : DifferentiableOn ℂ H (domain J)) {x : Points l} (hx : wick x ∈ domain J)
    (he : G ∘ wick =ᶠ[𝓝 x] H ∘ wick) : EqOn G H (domain J) :=
  real_form_unique (domain_open _) (domain_convex _) h k (wickLinear l) wick_span hx he

theorem windows_unique (C : Cut n m l) (V : Window n) (W : Window m)
    (h : DifferentiableOn ℂ G (domain (afterFirst l)))
    (k : DifferentiableOn ℂ H (domain (afterFirst l)))
    (he : ∀ q : RationalPoints n, embed q ∈ V.region →
      ∀ r : RationalPoints m, embed r ∈ W.region →
        G (reflectedPoint C (embed q) (embed r)) = H (reflectedPoint C (embed q) (embed r))) :
    EqOn G H (domain (afterFirst l)) := by
  have hwin : EqOn (G ∘ wick) (H ∘ wick) (C.reflectJoin '' (V.region ×ˢ W.region)) := by
    rintro _ ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
    have hz := reflected_mem C (V.inside hx) (W.inside hy)
    obtain ⟨q,hq⟩ := sample_sequence x
    obtain ⟨p,hp⟩ := sample_sequence y
    have hxy := (C.reflectJoin.continuous.tendsto (x,y)).comp (hq.prodMk_nhds hp)
    have ht := ((wick_continuous _).tendsto _).comp hxy
    have hG := (h.continuousOn.continuousAt ((domain_open _).mem_nhds hz)).tendsto.comp ht
    have hH := (k.continuousOn.continuousAt ((domain_open _).mem_nhds hz)).tendsto.comp ht
    refine tendsto_nhds_unique (hG.congr' ?_) hH
    filter_upwards [hq.eventually (V.isOpen.eventually_mem hx),
      hp.eventually (W.isOpen.eventually_mem hy)] with j hj hk
    exact he (q j) hj (p j) hk
  obtain ⟨x,hx⟩ := V.nonempty
  obtain ⟨y,hy⟩ := W.nonempty
  apply wick_unique h k (x := C.reflectJoin (x,y)) (reflected_mem C (V.inside hx) (W.inside hy))
  have ho := C.reflectJoin.isOpenMap _ (V.isOpen.prod W.isOpen)
  exact (ho.eventually_mem (mem_image_of_mem C.reflectJoin
    (show (x,y) ∈ V.region ×ˢ W.region from ⟨hx,hy⟩))).mono (fun _ h => hwin h)

end TensorWightman.QFT.Forward
