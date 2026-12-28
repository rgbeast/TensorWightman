module

public import TensorWightman.Fields

@[expose] public section

/-! Vacuum products, the Poincaré group and the algebraic domain. -/
section
/-! Strong continuity of field products on the common domain.
Separate continuity is upgraded by the Baire theorem. -/
open MeasureTheory Filter Topology Set Function
open scoped Real InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Products
open Schwartz (S)
variable {P Q : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable {D : Submodule ℂ E}

lemma detect (hd : Dense (D : Set E)) {a : ℝ} {u : E} (ha : 0 ≤ a)
    (h : ∀ v : D, ‖⟪(v : E),u⟫_ℂ‖ ≤ ‖(v : E)‖ * a) : ‖u‖ ≤ a := by
  have he : IsClosed {v : E | ‖⟪v,u⟫_ℂ‖ ≤ ‖v‖ * a} :=
    isClosed_le (continuous_id.inner continuous_const).norm (continuous_norm.mul continuous_const)
  have hx : ‖⟪u,u⟫_ℂ‖ ≤ ‖u‖ * a :=
    closure_minimal (show (D : Set E) ⊆ _ from fun w hw => h ⟨w,hw⟩) he (hd u)
  rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_norm,pow_two] at hx
  rcases (norm_nonneg u).eq_or_lt with h|h
  · exact h ▸ ha
  exact le_of_mul_le_mul_left hx h

lemma ext (hd : Dense (D : Set E)) {u w : E}
    (h : ∀ v : D, ⟪(v : E),u⟫_ℂ = ⟪(v : E),w⟫_ℂ) : u = w := by
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  apply detect hd le_rfl
  intro v
  rw [inner_sub_right,h,sub_self,norm_zero,mul_zero]

lemma strong (hd : Dense (D : Set E)) (A : S P →ₗ[ℂ] E)
    (h : ∀ v : D, Continuous (fun f => ⟪(v : E),A f⟫_ℂ)) : Continuous A := by
  let : BaireSpace (S P) := Schwartz.baire
  let C (n : ℕ) := {f : S P | ∀ v : D, ‖⟪(v : E),A f⟫_ℂ‖ ≤ ‖(v : E)‖ * n}
  have hc (n : ℕ) : IsClosed (C n) := by
    simp only [C,ofPred_forall]
    exact isClosed_iInter fun v => isClosed_le (h v).norm continuous_const
  have hu : ⋃ n, C n = univ := by
    apply eq_univ_of_forall
    intro f
    obtain ⟨n,hn⟩ := exists_nat_gt ‖A f‖
    exact mem_iUnion.mpr ⟨n,fun v => (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left hn.le (norm_nonneg _))⟩
  obtain ⟨n,f,hf⟩ := nonempty_interior_of_iUnion_of_closed hc hu
  have hb : ∀ᶠ g in 𝓝 (0 : S P), ‖A g‖ ≤ 2*n := by
    have ht : Tendsto (fun g : S P => g + f) (𝓝 0) (𝓝 f) := by
      simpa using! (tendsto_id (x := (𝓝 (0 : S P)))).add (tendsto_const_nhds (x := f))
    filter_upwards [ht.eventually (mem_interior_iff_mem_nhds.mp hf)] with g hg
    rw [show A g = A (g + f) - A f by rw [map_add,add_sub_cancel_right],two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (detect hd (by positivity) hg)
      (detect hd (by positivity) (interior_subset hf)))
  apply continuous_of_continuousAt_zero A
  rw [ContinuousAt,map_zero,Metric.tendsto_nhds]
  intro ε he
  let c := (2*n + 1 : ℝ)/ε
  have hc' : 0 < c := by dsimp only [c]; positivity
  have ht : Tendsto (fun g : S P => (c : ℂ) • g) (𝓝 0) (𝓝 0) := by
    simpa using! ((continuous_const (y := (c:ℂ))).smul
      (continuous_id (X := S P))).tendsto 0
  filter_upwards [ht.eventually hb] with g hg
  rw [dist_zero_right]
  rw [_root_.map_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg hc'.le] at hg
  apply lt_of_mul_lt_mul_left _ hc'.le
  rw [show c * ε = 2 * n + 1 from div_mul_cancel₀ _ he.ne']
  linarith

variable {Y Z : Type} [TopologicalSpace Y] [FirstCountableTopology Y]
    [TopologicalSpace Z] [AddCommGroup Z] [IsTopologicalAddGroup Z]

lemma closed_small {s : Set Z} (hs : s ∈ 𝓝 (0 : Z)) :
    ∃ V ∈ 𝓝 (0 : Z), IsClosed V ∧ ∀ a ∈ V, ∀ b ∈ V, a-b ∈ s := by
  have ht : Tendsto (fun x : Z × Z => x.1 - x.2) (𝓝 (0,0)) (𝓝 0) := by
    simpa using! (show Continuous (fun x : Z × Z => x.1 - x.2) from continuous_fst.sub continuous_snd).tendsto (0,0)
  obtain ⟨u,hu,v,hv,h⟩ := mem_nhds_prod_iff.mp (ht hs)
  obtain ⟨V,hV,hc,he⟩ := exists_mem_nhds_isClosed_subset (inter_mem hu hv)
  exact ⟨V,hV,hc,fun _ ha _ hb => h (a := (_, _)) ⟨(he ha).1,(he hb).2⟩⟩

lemma uniform {A : S P → Y → Z} (add : ∀ f g y, A (f+g) y = A f y + A g y)
    (h₁ : ∀ y, Continuous (fun f => A f y)) (h₂ : ∀ f, Continuous (A f))
    (y : Y) (h0 : ∀ f, A f y = 0) :
    Tendsto (fun p : S P × Y => A p.1 p.2) (𝓝 (0,y)) (𝓝 0) := by
  let : BaireSpace (S P) := Schwartz.baire
  intro s hs
  obtain ⟨V,hV,hc,hsub⟩ := closed_small hs
  obtain ⟨U,hU⟩ := (𝓝 y).exists_antitone_basis
  let C (n : ℕ) := {f : S P | ∀ z ∈ U n, A f z ∈ V}
  have hclosed (n : ℕ) : IsClosed (C n) := by
    simp only [C,ofPred_forall]
    exact isClosed_iInter fun z => isClosed_iInter fun _ => hc.preimage (h₁ z)
  have hu : ⋃ n, C n = univ := by
    apply eq_univ_of_forall
    intro f
    have ht := (h₂ f).tendsto y
    rw [h0] at ht
    obtain ⟨n,hn⟩ := hU.mem_iff.mp (ht hV)
    exact mem_iUnion.mpr ⟨n,fun _ hz => hn hz⟩
  obtain ⟨n,f,hf⟩ := nonempty_interior_of_iUnion_of_closed hclosed hu
  have ht : Tendsto (fun g : S P => g + f) (𝓝 0) (𝓝 f) := by
    simpa using! (tendsto_id (x := (𝓝 (0 : S P)))).add (tendsto_const_nhds (x := f))
  apply mem_of_superset (prod_mem_nhds (ht (mem_interior_iff_mem_nhds.mp hf)) (hU.mem n))
  rintro ⟨g,z⟩ ⟨hg,hz⟩
  change g + f ∈ C n at hg
  have he := hsub _ (hg z hz) _ (interior_subset hf z hz)
  rw [add,add_sub_cancel_right] at he
  exact he

theorem joint {A : S P → Y → Z} (add : ∀ f g y, A (f+g) y = A f y + A g y)
    (h₁ : ∀ y, Continuous (fun f => A f y)) (h₂ : ∀ f, Continuous (A f)) :
    Continuous (fun p : S P × Y => A p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨f,y⟩
  let G (f : S P) (z : Y) := A f z - A f y
  have he := uniform (A := G) (fun f g z => by simp only [G,add]; abel)
    (fun z => (h₁ z).sub (h₁ y)) (fun g => (h₂ g).sub continuous_const) y (fun _ => sub_self _)
  have ht : Tendsto (fun p : S P × Y => (p.1 - f,p.2)) (𝓝 (f,y)) (𝓝 (0,y)) := by
    simpa using! (show Continuous (fun p : S P × Y => (p.1 - f,p.2)) by fun_prop).tendsto (f,y)
  have hc := ((he.comp ht).add (((h₂ f).comp continuous_snd).tendsto (f,y))).add
    (((h₁ y).comp continuous_fst).tendsto (f,y))
  have hs := hc.sub (tendsto_const_nhds (x := A f y))
  change Tendsto _ _ (𝓝 (A f y))
  simp only [zero_add,comp_apply,add_sub_cancel_right] at hs
  apply hs.congr
  rintro ⟨g,z⟩
  have ha (z : Y) : A (g-f) z = A g z - A f z := by
    rw [eq_sub_iff_add_eq,← add,sub_add_cancel]
  simp only [G,ha]
  abel

end TensorWightman.QFT.Products
namespace TensorWightman.QFT.Wightman.System
open Corr (SpaceTest)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : Type} [AddCommGroup L] [Module ℂ L]
    {d : Last.Data E} (W : System d L)

/-- A finite left prefix and its formal adjoint on the common domain. -/
structure Prefix (W : System d L) where
  act : W.domain →ₗ[ℂ] W.domain
  star : W.domain →ₗ[ℂ] W.domain
  pair : ∀ x y : W.domain, ⟪(act x : E),(y : E)⟫_ℂ = ⟪(x : E),(star y : E)⟫_ℂ

def empty : W.Prefix := ⟨LinearMap.id,LinearMap.id,fun _ _ => rfl⟩

variable {W}
def Prefix.push (B : W.Prefix) (i : L) (f : SpaceTest) : W.Prefix where
  act := B.act.comp (W.field i f)
  star := (W.field (W.adjointLabel i) (Corr.adj f)).comp B.star
  pair _ _ := (B.pair _ _).trans (W.adjoint _ _ _ _)

lemma Prefix.pair' (B : W.Prefix) (x y : W.domain) :
    ⟪(x : E),(B.act y : E)⟫_ℂ = ⟪(B.star x : E),(y : E)⟫_ℂ := by
  rw [← inner_conj_symm,B.pair,inner_conj_symm]

def Prefix.linear (B : W.Prefix) (i : L) (v : W.domain) : SpaceTest →ₗ[ℂ] E where
  toFun f := (B.act (W.field i f v) : E)
  map_add' f g := by simp only [map_add,LinearMap.add_apply,Submodule.coe_add]
  map_smul' c f := by simp only [_root_.map_smul,LinearMap.smul_apply,Submodule.coe_smul_of_tower,
    RingHom.id_apply]

theorem Prefix.continuous (B : W.Prefix) (i : L) (v : W.domain) :
    Continuous (fun f => (B.act (W.field i f v) : E)) := by
  apply Products.strong W.dense (B.linear i v)
  intro w
  have he : (fun f => ⟪(w : E),B.linear i v f⟫_ℂ) =
      (fun f => ⟪(B.star w : E),(W.field i f v : E)⟫_ℂ) := funext fun _ => B.pair' _ _
  rw [he]
  exact continuous_const.inner (W.tempered i v)

variable (W)
def letters {n : ℕ} (i : Fin n → L) (f : Fin n → SpaceTest) : W.domain :=
  word W.field W.Ω (List.ofFn (fun k => (i k, f k)))

lemma cons {n : ℕ} (i : Fin (n+1) → L) (f : Fin (n+1) → SpaceTest) :
    W.letters i f = W.field (i 0) (f 0) (W.letters (Fin.tail i) (Fin.tail f)) := by
  rw [letters,List.ofFn_succ,word]
  rfl

theorem ordered (n : ℕ) (B : W.Prefix) (i : Fin n → L) :
    Continuous (fun f => (B.act (W.letters i f) : E)) := by
  induction n generalizing B with
  | zero =>
    simp only [letters,List.ofFn_zero,word]
    exact continuous_const
  | succ n ih =>
    let A (f : SpaceTest) (g : Fin n → SpaceTest) :=
      (B.act (W.field (i 0) f (W.letters (Fin.tail i) g)) : E)
    have c := Products.joint (A := A)
      (fun f g y => by simp only [A,map_add,LinearMap.add_apply,Submodule.coe_add])
      (fun y => B.continuous _ _)
      (fun f => ih (B.push (i 0) f) (Fin.tail i))
    have h : Continuous (fun f : Fin (n+1) → SpaceTest => (f 0,Fin.tail f)) :=
      (continuous_apply _).prodMk (continuous_pi fun _ => continuous_apply _)
    simp only [W.cons]
    exact c.comp h

theorem continuous_word {n : ℕ} (i : Fin n → L) :
    Continuous (fun f => (W.letters i f : E)) := W.ordered n W.empty i

end TensorWightman.QFT.Wightman.System
end
end

section
/-! The usual translated Schwartz test, constructed by conjugating
a continuous modulation with Fourier transform. Local continuity
of translated words follows from separate continuity in each slot. -/
open Set Function Filter Topology
open scoped Real InnerProductSpace ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Reconstruction
open Profile Last Last.Bochner Wightman
open Corr (SpaceTest)

variable {L : Type} [AddCommGroup L] [Module ℂ L]
open Residual

def shiftTest (a : H4) (f : SpaceTest) : SpaceTest :=
  Bochner.transform (Modulation.shift (K := waves (.refl ℝ H4)) (waves_re _)
    (Bochner.transform.symm f) a)

lemma shift_value (a : H4) (f : SpaceTest) (x : H4) : shiftTest a f x = f (x-a) := by
  let g := Bochner.transform.symm f
  have he : Bochner.transform g = f := Bochner.transform.apply_symm_apply _
  change Bochner.transform _ x = _
  conv_rhs => rw [← he]
  rw [Bochner.forward,Bochner.forward,neg_sub,sub_eq_neg_add]
  apply MeasureTheory.integral_congr_ae
  exact Eventually.of_forall fun p => by
    dsimp only
    rw [mode_add,mul_assoc]
    rfl

lemma shift_continuous (f : SpaceTest) : Continuous (fun a => shiftTest a f) :=
  Bochner.transform.continuous.comp
    (Modulation.shift_continuous (K := waves (.refl ℝ H4)) (waves_re _)
      (Bochner.transform.symm f))

def shiftWord (x : H4) (l : Words L) : Words L :=
  l.map fun p => (p.1,shiftTest x p.2)

omit [AddCommGroup L] [Module ℂ L] in
lemma shift_cons (x : H4) (i : L) (f : SpaceTest) (r : Words L) :
    shiftWord x ((i,f)::r) = (i,shiftTest x f)::shiftWord x r := rfl

namespace Functionals
variable (W : Functionals L)

/-- Translate one block with an arbitrary fixed left context. -/
lemma continuous_block (l r : Words L) : Continuous (fun x => W.W (l ++ shiftWord x r)) := by
  induction r generalizing l with
  | nil =>
    change Continuous (fun _ : H4 => W.W (l ++ []))
    exact continuous_const
  | cons a r ih =>
    rcases a with ⟨i,f⟩
    let A (g : SpaceTest) (x : H4) := W.W (l ++ (i,g)::shiftWord x r)
    have ha (g h : SpaceTest) (x : H4) : A (g+h) x = A g x + A h x := by
      simp only [A,W.at_slot,map_add]
    have hc (g : SpaceTest) : Continuous (A g) := by
      simpa [A] using! ih (l ++ [(i,g)])
    have ht := Products.joint (A := A) ha (fun x => W.tempered l (shiftWord x r) i) hc
    exact ht.comp ((shift_continuous f).prodMk continuous_id)

def coefficient (l r : Words L) (x : H4) := W.kernel l (shiftWord x r)

lemma continuous_coefficient (l r : Words L) : Continuous (W.coefficient l r) :=
  W.continuous_block _ _

end Functionals

end TensorWightman.QFT.Reconstruction
end
end

section
/-! Affine transformations of the time-last spacetime. The linear
part preserves the quadratic form, orientation and forward cone. -/
open Set Function Filter Topology
open scoped Real InnerProductSpace ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Reconstruction
open Profile Last Last.Bochner Wightman
open Corr (SpaceTest)

structure Frame where
  lin : Last.Proper
  offset : H4

namespace Frame

def idLin : Last.Proper :=
  ⟨1,show LinearMap.det (1 : H4 →ₗ[ℝ] H4) = 1 from map_one _,fun _ => rfl,fun _ => Iff.rfl⟩

def mulLin (a b : Last.Proper) : Last.Proper :=
  ⟨a.val*b.val,by
    change LinearMap.det (a.val.val.toLinearMap * b.val.val.toLinearMap) = 1
    rw [map_mul,a.property.1,b.property.1,one_mul],
    fun x => (a.property.2.1 _).trans (b.property.2.1 x),
    fun x => (a.property.2.2 _).trans (b.property.2.2 x)⟩

lemma undo (a : Last.Proper) (x : H4) : a.val.val ((a.val⁻¹).val x) = x := by
  change (a.val.val * (a.val⁻¹).val) x = _
  rw [Units.mul_inv]
  rfl

lemma undo' (a : Last.Proper) (x : H4) : (a.val⁻¹).val (a.val.val x) = x := by
  change ((a.val⁻¹).val * a.val.val) x = _
  rw [Units.inv_mul]
  rfl

def invLin (a : Last.Proper) : Last.Proper :=
  ⟨a.val⁻¹,by
    have h : a.val.val.toLinearMap * (a.val⁻¹).val.toLinearMap = 1 := LinearMap.ext (undo a)
    have hh := congrArg (fun T : H4 →ₗ[ℝ] H4 => LinearMap.det T) h
    rwa [map_mul,a.property.1,one_mul,map_one] at hh,
    fun x => by rw [← a.property.2.1 ((a.val⁻¹).val x),undo],
    fun x => by rw [← a.property.2.2 ((a.val⁻¹).val x),undo]⟩

def coordinates : Frame ≃ Last.Proper × H4 where
  toFun g := (g.lin,g.offset)
  invFun z := ⟨z.1,z.2⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

lemma ext {g h : Frame} (hl : g.lin.val = h.lin.val) (ho : g.offset = h.offset) : g = h :=
  coordinates.injective (Prod.ext (Subtype.ext hl) ho)

instance : Group Frame where
  mul g h := ⟨mulLin g.lin h.lin,g.lin.val.val h.offset + g.offset⟩
  one := ⟨idLin,0⟩
  inv g := ⟨invLin g.lin,-(g.lin.val⁻¹).val g.offset⟩
  mul_assoc g h k := by
    apply ext (mul_assoc g.lin.val h.lin.val k.lin.val)
    change g.lin.val.val (h.lin.val.val k.offset) + (g.lin.val.val h.offset + g.offset) =
      g.lin.val.val (h.lin.val.val k.offset + h.offset) + g.offset
    rw [map_add,add_assoc]
  one_mul g := ext (one_mul g.lin.val) (add_zero g.offset)
  mul_one g := ext (mul_one g.lin.val)
    (show g.lin.val.val 0 + g.offset = g.offset by rw [map_zero,zero_add])
  inv_mul_cancel g := ext (inv_mul_cancel g.lin.val) (add_neg_cancel _)

def move (x : H4) : Frame := ⟨idLin,x⟩

def boostAt (b : Space3) : Frame := ⟨Last.proper (QFT.frame b),0⟩

lemma product (g h : Frame) :
    (g*h).lin.val = g.lin.val*h.lin.val ∧
    (g*h).offset = g.lin.val.val h.offset + g.offset := ⟨rfl,rfl⟩

lemma linear_boost (b : Space3) :
    (Last.lorentz (boostAt b).lin).toCLM = QFT.B b := Last.out_into _

end Frame

end TensorWightman.QFT.Reconstruction
end
end

section
/-! Lorentz action on component labels and the geometric pullback
on Schwartz functions. Both extend to finite words. -/
open Set Function Filter Topology
open scoped Real InnerProductSpace ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Reconstruction
open Profile Last Last.Bochner Wightman
open Corr (SpaceTest)

variable {L : Type} [AddCommGroup L] [Module ℂ L]

namespace Frame

def inverseLinear (g : Frame) : H4 ≃L[ℝ] H4 where
  toLinearEquiv := {
    toLinearMap := (g.lin.val⁻¹).val.toLinearMap
    invFun := g.lin.val.val
    left_inv := undo g.lin
    right_inv := undo' g.lin }
  continuous_toFun := (g.lin.val⁻¹).val.continuous
  continuous_invFun := g.lin.val.val.continuous

def onTest (g : Frame) (f : SpaceTest) : SpaceTest :=
  shiftTest g.offset (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ g.inverseLinear f)

lemma pullback (g : Frame) (f : SpaceTest) (x : H4) :
    g.onTest f x = f ((g.lin.val⁻¹).val (x - g.offset)) := shift_value _ _ _

lemma pull_forward (g : Frame) (f : SpaceTest) (x : H4) :
    g.onTest f (g.lin.val.val x + g.offset) = f x := by
  rw [pullback,add_sub_cancel_right,undo']

lemma test_mul (g h : Frame) (f : SpaceTest) :
    (g*h).onTest f = g.onTest (h.onTest f) := by
  apply SchwartzMap.ext
  intro x
  let y := ((g*h).lin.val⁻¹).val (x - (g*h).offset)
  have he : x = (g*h).lin.val.val y + (g*h).offset := by
    dsimp only [y]
    rw [undo,sub_add_cancel]
  rw [he,pull_forward,(product g h).1,(product g h).2]
  change f y = g.onTest (h.onTest f) (g.lin.val.val (h.lin.val.val y) + _)
  rw [← add_assoc,← map_add,pull_forward,pull_forward]

lemma test_move (x : H4) (f : SpaceTest) : (move x).onTest f = shiftTest x f := by
  apply SchwartzMap.ext
  intro p
  rw [pullback,shift_value]
  rfl

lemma test_adj (g : Frame) (f : SpaceTest) : g.onTest (Corr.adj f) = Corr.adj (g.onTest f) := by
  apply SchwartzMap.ext
  intro x
  rw [pullback,Corr.adj_apply,Corr.adj_apply,pullback]

end Frame

/-- The label action factors through the homogeneous Lorentz group. -/
structure Labels (L : Type) [AddCommGroup L] [Module ℂ L] where
  transform : Last.Proper → L ≃ₗ[ℂ] L
  product : ∀ g h i, transform (Frame.mulLin g h) i = transform g (transform h i)

namespace Labels
variable (R : Labels L)

def onLabel (g : Frame) := R.transform g.lin

lemma onLabel_mul (g h : Frame) (i : L) :
    R.onLabel (g*h) i = R.onLabel g (R.onLabel h i) := R.product g.lin h.lin i

lemma onLabel_move (x : H4) (i : L) : R.onLabel (Frame.move x) i = i := by
  change R.transform Frame.idLin i = i
  apply (R.transform Frame.idLin).injective
  rw [← R.product]
  have he : Frame.mulLin Frame.idLin Frame.idLin = Frame.idLin :=
    Subtype.ext (one_mul _)
  rw [he]

def act (g : Frame) (l : Words L) : Words L :=
  l.map fun a => (R.onLabel g a.1,g.onTest a.2)

lemma act_cons (g : Frame) (i : L) (f : SpaceTest) (l : Words L) :
    R.act g ((i,f)::l) = (R.onLabel g i,g.onTest f)::R.act g l := rfl

lemma act_mul (g h : Frame) (l : Words L) : R.act (g*h) l = R.act g (R.act h l) := by
  simp only [act,List.map_map,Function.comp_def,R.onLabel_mul,Frame.test_mul]

lemma act_move (x : H4) (l : Words L) : R.act (Frame.move x) l = shiftWord x l := by
  simp only [act,shiftWord,R.onLabel_move,Frame.test_move]

end Labels

namespace Functionals
variable (W : Functionals L) (R : Labels L)

structure Covariant : Prop where
  adjoint : ∀ g i, R.onLabel g (W.A i) = W.A (R.onLabel g i)
  invariant : ∀ g l, W.W (R.act g l) = W.W l

variable {W R}

lemma Covariant.dagger_act (h : W.Covariant R) (g : Frame) (l : Words L) :
    dagger W.A (R.act g l) = R.act g (dagger W.A l) := by
  simp only [dagger,Labels.act,← List.map_reverse,List.map_map,Function.comp_def,
    h.adjoint,Frame.test_adj]

lemma Covariant.gram (h : W.Covariant R) (g : Frame) (l r : Words L) :
    W.kernel l r = W.kernel (R.act g l) (R.act g r) := by
  rw [kernel,kernel,h.dagger_act,← h.invariant g (dagger W.A l ++ r)]
  simp only [Labels.act,List.map_append]

end Functionals

end TensorWightman.QFT.Reconstruction
end
end

section
/-! Tools for defining operators by their polynomial matrix elements.
Only the finite span is used as a domain. -/
open Set Function Filter Topology
open scoped Real InnerProductSpace ComplexConjugate
noncomputable section
namespace TensorWightman.QFT.Reconstruction
open Profile Last Last.Bochner

variable {I : Type} {K : I → I → ℂ}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (V : Cyclic K E)
namespace Cyclic

def domain : Submodule ℂ E := Submodule.span ℂ (range V.ket)

def element (i : I) : V.domain := ⟨V.ket i,Submodule.subset_span ⟨i,rfl⟩⟩

@[simp] lemma value (i : I) : (V.element i : E) = V.ket i := rfl

lemma test {u v : E} (h : ∀ i, ⟪V.ket i,u⟫_ℂ = ⟪V.ket i,v⟫_ℂ) : u = v :=
  sub_eq_zero.mp (V.total.test _ (fun i => by rw [inner_sub_right,h,sub_self]))

lemma check {u v : V.domain} (h : ∀ i, ⟪V.ket i,(u : E)⟫_ℂ = ⟪V.ket i,(v : E)⟫_ℂ) : u = v :=
  Subtype.ext (V.test h)

lemma induction (p : V.domain → Prop)
    (hi : ∀ i, p (V.element i)) (hz : p 0)
    (ha : ∀ x y, p x → p y → p (x+y)) (hc : ∀ c : ℂ, ∀ x, p x → p (c • x))
    (v : V.domain) : p v := by
  have hp : ∃ h : (v : E) ∈ V.domain, p ⟨v,h⟩ := by
    refine TensorWightman.span_induction (p := fun u => ∃ h : u ∈ V.domain, p ⟨u,h⟩) v.2 ?_ ?_ ?_ ?_
    · rintro _ ⟨i,rfl⟩
      exact ⟨(V.element i).2,hi i⟩
    · exact ⟨V.domain.zero_mem,hz⟩
    · rintro a b ⟨h,h'⟩ ⟨k,k'⟩
      exact ⟨V.domain.add_mem h k,ha _ _ h' k'⟩
    · rintro c a ⟨h,h'⟩
      exact ⟨V.domain.smul_mem c h,hc c _ h'⟩
  exact hp.choose_spec

lemma on_elements {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    {P Q : V.domain →ₗ[ℂ] Y} (h : ∀ i, P (V.element i) = Q (V.element i)) : P = Q := by
  apply LinearMap.ext
  exact V.induction _ h (by rw [map_zero,map_zero])
    (fun x y hx hy => by rw [map_add,map_add,hx,hy])
    (fun c x hx => by rw [map_smul,map_smul,hx])

lemma by_matrix {P Q : V.domain →ₗ[ℂ] V.domain}
    (h : ∀ i j, ⟪V.ket i,(P (V.element j) : E)⟫_ℂ =
      ⟪V.ket i,(Q (V.element j) : E)⟫_ℂ) : P = Q :=
  V.on_elements fun j => V.check fun i => h i j

/-- A pair of adjoint prescriptions on the generating family determines
a linear map on its span, even if the family has relations. -/
lemma implement (a b : I → I) (h : ∀ i j, K i (a j) = K (b i) j) (u : V.domain) :
    ∃ v : V.domain, ∀ i, ⟪V.ket i,(v : E)⟫_ℂ = ⟪V.ket (b i),(u : E)⟫_ℂ := by
  refine V.induction (fun u => ∃ v : V.domain, ∀ i,
    ⟪V.ket i,(v : E)⟫_ℂ = ⟪V.ket (b i),(u : E)⟫_ℂ) ?_ ?_ ?_ ?_ u
  · exact fun j => ⟨V.element (a j),fun i => by rw [V.value,V.value,V.gram,V.gram,h]⟩
  · exact ⟨0,by simp⟩
  · rintro x y ⟨v,hv⟩ ⟨w,hw⟩
    exact ⟨v+w,fun i => by simp only [Submodule.coe_add,inner_add_right,hv,hw]⟩
  · rintro c x ⟨v,hv⟩
    exact ⟨c • v,fun i => by simp only [Submodule.coe_smul_of_tower,inner_smul_right,hv]⟩

def operator (a b : I → I) (h : ∀ i j, K i (a j) = K (b i) j) :
    V.domain →ₗ[ℂ] V.domain where
  toFun u := (V.implement a b h u).choose
  map_add' u v := V.check fun i => by
    rw [(V.implement a b h (u+v)).choose_spec]
    simp only [Submodule.coe_add,inner_add_right,(V.implement a b h _).choose_spec]
  map_smul' c u := V.check fun i => by
    rw [(V.implement a b h (c • u)).choose_spec]
    simp only [RingHom.id_apply,Submodule.coe_smul_of_tower,inner_smul_right,
      (V.implement a b h _).choose_spec]

lemma operator_read (a b : I → I) (h : ∀ i j, K i (a j) = K (b i) j) (u : V.domain) (i : I) :
    ⟪V.ket i,(V.operator a b h u : E)⟫_ℂ = ⟪V.ket (b i),(u : E)⟫_ℂ :=
  (V.implement a b h u).choose_spec i

lemma operator_element (a b : I → I) (h : ∀ i j, K i (a j) = K (b i) j) (j : I) :
    V.operator a b h (V.element j) = V.element (a j) := by
  apply V.check
  intro i
  rw [V.operator_read,V.value,V.value,V.gram,V.gram,h]

end Cyclic

end TensorWightman.QFT.Reconstruction
end
end
