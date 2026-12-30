/-
Copyright (c) 2026 1goddogr. All rights reserved.
Released under the Apache License, Version 2.0.
SPDX-License-Identifier: Apache-2.0
Authors: 1goddogr

Source: 1goddogr, "Kaplansky's sixth conjecture",
Hexagon 2612.01429v1 (December 12, 2026).
https://hexagonmath.org/2612.01429v1
-/
module

public import LeanK6.TensorNorms.FusionNorms.Minima
public import LeanK6.TensorNorms.FusionNorms.Wave
public import LeanK6.TensorNorms.FusionNorms.Cells
public import LeanK6.InvariantTensors.IntegralBases

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Norms on the morphisms of K, in coordinates -/
noncomputable section
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 140000

namespace LeanK6.Statements.Fusion
open CategoryTheory MonoidalCategory Matrix Module Limits
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.Ultra LeanK6.Orthogonal
open LeanK6.Flag.TensorSlots LeanK6.Simple LeanK6.Exhaust
open scoped Kronecker
attribute [local implicit_reducible] LeanK6.Power.Half.Double.Letter.tensor
  LeanK6.Power.Half.Double.Letter.empty LeanK6.Flag.TensorSlots.State.contra
  LeanK6.Flag.TensorSlots.State.sumWord

universe v u

/-- `transport_gap` for morphism spaces in any universe. -/
theorem gap_transport {K V U : Type} {X Y : Type v} [Field K]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]
    [Module.Finite K V] [Module.Finite K X]
    {w : AddValuation K (WithTop ℝ)} {s : X → WithTop ℝ} {t : Y → WithTop ℝ}
    (h : IsNorm w s) (B : ScalarBalls w) (hw : Function.Surjective w)
    (f : X ≃ₗ[K] V) (g : Y ≃ₗ[K] U) (e : U ≃ₗ[K] Dual K V)
    {C : WithTop ℝ} (q : PairingGap w s t (g.trans (e.trans f.dualMap)) C) :
    PairingGap w (s ∘ f.symm) (t ∘ g.symm) e C := by
  have h' : IsNorm w (s ∘ f.symm) := h.pullback f.symm.toLinearMap f.symm.injective
  have eq (y : U) : dual w (s ∘ f.symm) (e y) = dual w s (f.dualMap (e y)) := by
    apply le_antisymm
    · apply (h.dual_iff B hw _ _).mpr
      intro x
      simpa only [Function.comp_apply,f.symm_apply_apply] using! h'.dual_le B hw (e y) (f x)
    · apply (h'.dual_iff B hw _ _).mpr
      intro v
      have k := h.dual_le B hw (f.dualMap (e y)) (f.symm v)
      change _ ≤ w (e y (f (f.symm v))) at k
      rwa [f.apply_symm_apply] at k
  constructor
  · intro y
    rw [eq]
    simpa only [LinearEquiv.trans_apply,g.apply_symm_apply] using! q.lower (g.symm y)
  · intro y
    rw [eq]
    simpa only [LinearEquiv.trans_apply,g.apply_symm_apply] using! q.upper (g.symm y)

theorem sum_inst {S M : Type} [AddCommMonoid M] (I J : Fintype S) (f : S → M) (a : M)
    (h : @Finset.sum S M _ (@Finset.univ S I) f = a) :
    @Finset.sum S M _ (@Finset.univ S J) f = a := by
  cases Subsingleton.elim I J
  exact h

section Homs
variable {L H ι : Type} [Field L] [Ring H] [HopfAlgebra L H] [Fintype ι] [DecidableEq ι]
  {t : Table ι} {b : Basis ι L H} {hb : Fits b t}
  {𝒦 : Type u} [Category.{v} 𝒦] [Preadditive 𝒦] [Linear L 𝒦] {S : Type} [Fintype S]
  [MonoidalCategory 𝒦] [HasFiniteBiproducts 𝒦] (T : Simples L 𝒦 S) (D : TwoSided 𝒦)
  (F : 𝒦 ⥤ Center (RepCat L H)) [F.Monoidal] [F.Faithful]
  [(F ⋙ Center.forget (RepCat L H)).Additive] [(F ⋙ Center.forget (RepCat L H)).Linear L]

local notation "𝓘" => Model.interpret T D F

theorem letters_nonempty (i : S) : Nonempty (T.letters b hb F i).V := by
  by_contra h
  rw [not_nonempty_iff] at h
  refine T.nonzero i (valLin_injective (LeanK6.Simple.Iso.refl (img b hb F (T.obj i)))
    (LeanK6.Simple.Iso.refl (img b hb F (T.obj i))) ?_)
  ext a
  exact h.elim a

variable (b hb) in
/-- The morphisms of K between words, as morphisms in Rep D(H). -/
def homs : Fus.Homs b hb (T.letters b hb F) where
  hom u v := LinearMap.range (valLin (𝓘 u).e (𝓘 v).e)
  le u v := by rintro _ ⟨f,rfl⟩; exact val_maps _ _ f
  comp := by
    rintro U V W u v w _ _ ⟨g,rfl⟩ ⟨f,rfl⟩
    exact ⟨f ≫ g,val_comp _ _ _ f g⟩
  tensor := by
    rintro U V W Z u v w z _ _ ⟨f,rfl⟩ ⟨g,rfl⟩
    exact ⟨f ⊗ₘ g,val_tensor _ _ _ _ f g⟩
  nonempty := letters_nonempty T F
  scalar := by
    rintro i _ ⟨f,rfl⟩
    obtain ⟨c,hc⟩ := T.scalar i f
    refine ⟨c,?_⟩
    rw [hc,map_smul]
    exact congrArg (c • ·) (val_id _)
  distinct := by
    rintro i j h _ ⟨f,rfl⟩
    rw [show f = 0 from T.distinct i j h f,map_zero]
  split := by
    intro U u
    obtain ⟨m,e,q,h⟩ := T.split (T.word D (𝓘 u).word)
    refine ⟨m,fun i a => ⟨valLin (LeanK6.Simple.Iso.refl _) (𝓘 u).e (e i a),_,rfl⟩,
      fun i a => ⟨valLin (𝓘 u).e (LeanK6.Simple.Iso.refl _) (q i a),_,rfl⟩,?_⟩
    have k := congrArg (valLin (𝓘 u).e (𝓘 u).e) h
    rw [map_sum] at k
    have main : ∑ i, ∑ a, val (LeanK6.Simple.Iso.refl _) (𝓘 u).e (e i a) *
        val (𝓘 u).e (LeanK6.Simple.Iso.refl _) (q i a) = 1 := by
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (k.trans (val_id _))
      rw [map_sum]
      exact Finset.sum_congr rfl fun a _ => (val_comp _ _ _ (q i a) (e i a)).symm
    intro inst
    exact sum_inst _ inst _ _ main

variable {U V W : LeanK6.Power.Half.Double.Letter.{0} t (read b)}

/-- The matrix of a morphism of K, as an isomorphism onto `homs`. -/
def homEquiv (u : Fus.Form b hb (T.letters b hb F) U) (v : Fus.Form b hb (T.letters b hb F) V) :
    (T.word D (𝓘 u).word ⟶ T.word D (𝓘 v).word) ≃ₗ[L] (homs b hb T D F).hom u v :=
  LinearEquiv.ofInjective _ (valLin_injective (𝓘 u).e (𝓘 v).e)

theorem homEquiv_val (u : Fus.Form b hb (T.letters b hb F) U)
    (v : Fus.Form b hb (T.letters b hb F) V) (f : T.word D (𝓘 u).word ⟶ T.word D (𝓘 v).word) :
    (homEquiv T D F u v f).val = val (𝓘 u).e (𝓘 v).e f := rfl

/-- The trace of an endomorphism of K, computed in the vector space F(X). -/
def traceK {X : 𝒦} (f : X ⟶ X) : L := Matrix.trace (RepCat.mat (F.map f).f)

theorem trace_val {X Y : 𝒦} (e : LeanK6.Simple.Iso (img b hb F X) U)
    (e' : LeanK6.Simple.Iso (img b hb F Y) V) (f : X ⟶ Y) (g : Y ⟶ X) :
    Matrix.trace (val e e' f * val e' e g) = traceK F (g ≫ f) := by
  have h : e'.g * (e'.f * mapMat b hb F (g ≫ f)) = mapMat b hb F (g ≫ f) := by
    rw [← Matrix.mul_assoc,e'.gf]; exact Matrix.one_mul _
  rw [← val_comp,val,Matrix.trace_mul_comm,h]
  rfl

variable (b hb) in
/-- F is dominant. So there are a word G and an epimorphism from F(G) to the regular module. -/
@[instance_reducible] def dominant_word (h : Dominant F) : Fus.Dominant b hb (T.letters b hb F) := by
  have hX := h (reg b)
  let X := hX.choose
  let R : Retract (reg b) ((F ⋙ Center.forget (RepCat L H)).obj X) := hX.choose_spec.some
  have hm := T.split X
  let m := hm.choose
  let e := hm.choose_spec.choose
  let q := hm.choose_spec.choose_spec.choose
  have hs : ∑ i, ∑ a, q i a ≫ e i a = 𝟙 X := hm.choose_spec.choose_spec.choose_spec
  let n := Fintype.card (Σ i, Fin (m i))
  let k : Fin n ≃ Σ i, Fin (m i) := (Fintype.equivFin _).symm
  let A : Fin n → 𝒦 := fun j => T.obj (k j).1
  let U : Fin n → LeanK6.Power.Half.Double.Letter.{0} t (read b) := fun j => T.letters b hb F (k j).1
  let c := isoS (F := F) (X := A) (U := U) (fun j => LeanK6.Simple.Iso.refl _)
  let s : ⨁ A ⟶ X := biproduct.desc fun j => e (k j).1 (k j).2
  let l : X ⟶ ⨁ A := biproduct.lift fun j => q (k j).1 (k j).2
  have hls : l ≫ s = 𝟙 X := by
    rw [biproduct.lift_desc]
    exact (k.sum_comp fun j : Σ i, Fin (m i) => q j.1 j.2 ≫ e j.1 j.2).trans
      ((Fintype.sum_sigma _).trans hs)
  let r : Matrix ι (img b hb F X).V L := RepCat.mat R.r
  let i : Matrix (img b hb F X).V ι L := RepCat.mat R.i
  have hri : r * i = 1 := congrArg RepCat.mat R.retract
  exact {
    letter := State.sumWord U
    form := .sum fun j => .atom (k j).1
    onto := r * mapMat b hb F s * c.g
    onto_good := by
      have h₁ : ∀ g, (mapMat b hb F s * c.g) * (State.sumWord U).R.mat g =
          (img b hb F X).R.mat g * (mapMat b hb F s * c.g) :=
        (Maps.comp (center_maps b hb (F.map s)) c.hg).1
      intro g
      have h₂ : r * (img b hb F X).R.mat g = (Faithful.L b hb).mat g * r :=
        (RepCat.maps R.r (b g)).symm
      rw [Matrix.mul_assoc r,Matrix.mul_assoc r,h₁ g,← Matrix.mul_assoc,h₂,Matrix.mul_assoc]
    point := c.f *ᵥ (mapMat b hb F l *ᵥ (i *ᵥ fun j => (t.unitCoeff j : L)))
    point_unit := by
      have h : r * mapMat b hb F s * c.g * c.f * mapMat b hb F l * i = 1 := by
        rw [Matrix.mul_assoc _ c.g,c.gf,Matrix.mul_one,Matrix.mul_assoc r,← mapMat_comp,hls,
          mapMat_id,Matrix.mul_one,hri]
      rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,h,Matrix.one_mulVec] }
end Homs

section Norms
variable {p : ℕ} [Fact p.Prime] {H ι : Type} [Ring H] [HopfAlgebra (Local p) H] [Fintype ι]
  [DecidableEq ι] {t : Table ι} {b : Basis ι (Local p) H} {hb : Fits b t}
  {𝒦 : Type u} [Category.{v} 𝒦] [Preadditive 𝒦] [Linear (Local p) 𝒦] {S : Type} [Fintype S]
  [MonoidalCategory 𝒦] [HasFiniteBiproducts 𝒦] (T : Simples (Local p) 𝒦 S) (D : TwoSided 𝒦)
  (F : 𝒦 ⥤ Center (RepCat (Local p) H))

/-- Additive norms r on the spaces Hom_K(X,Y) between words of K (and their finite direct
sums), superadditive for composition and tensor product, with 0 ≤ r^# − r ≤ c₀. Here r^# is
formed with the pairing (g,f) ↦ Tr F(g ∘ f). -/
structure WordNorms (c₀ : ℝ) where
  r : ∀ u v : Expression T.obj.Index, (T.word D u ⟶ T.word D v) → WithTop ℝ
  norm : ∀ u v : Expression T.obj.Index, IsNorm (ν p) (r u v)
  sharp : ∀ u v, TraceMinimum (ν p) (r u v) (r v u) (fun f g => traceK F (f ≫ g)) c₀
  comp : ∀ (u v w : Expression T.obj.Index) (f : T.word D u ⟶ T.word D v) (g : T.word D v ⟶ T.word D w),
    r v w g + r u v f ≤ r u w (f ≫ g)
  tensor : ∀ (u v w z : Expression T.obj.Index) (f : T.word D u ⟶ T.word D v) (g : T.word D w ⟶ T.word D z),
    r u v f + r w z g ≤ r (u.tensor w) (v.tensor z) (f ⊗ₘ g)

variable {T D F} in
/-- The identities, the structural isomorphisms and their inverses, the coevaluations and the
evaluations are integral. The minimum condition says that r of a matrix (f_ij) of maps is the
minimum of the r(f_ij). -/
structure WordNorms.Integral [BraidedCategory 𝒦] {c₀ : ℝ} (Q : WordNorms T D F c₀) : Prop where
  ident : ∀ u : Expression T.obj.Index, 0 ≤ Q.r u u (𝟙 _)
  assoc : ∀ u v w : Expression T.obj.Index, 0 ≤ Q.r ((u.tensor v).tensor w) (u.tensor (v.tensor w)) (α_ _ _ _).hom ∧
    0 ≤ Q.r (u.tensor (v.tensor w)) ((u.tensor v).tensor w) (α_ _ _ _).inv
  left : ∀ u : Expression T.obj.Index, 0 ≤ Q.r (.tensor .unit u) u (λ_ _).hom ∧ 0 ≤ Q.r u (.tensor .unit u) (λ_ _).inv
  right : ∀ u : Expression T.obj.Index, 0 ≤ Q.r (.tensor u .unit) u (ρ_ _).hom ∧ 0 ≤ Q.r u (.tensor u .unit) (ρ_ _).inv
  braid : ∀ u v : Expression T.obj.Index, 0 ≤ Q.r (.tensor u v) (.tensor v u) (β_ _ _).hom ∧
    0 ≤ Q.r (.tensor v u) (.tensor u v) (β_ _ _).inv
  ev : ∀ u : Expression T.obj.Index, 0 ≤ Q.r (.tensor u.dual u) .unit (D.ev (T.word D u)) ∧
    0 ≤ Q.r (.tensor u u.dual) .unit (D.evR (T.word D u))
  coev : ∀ u : Expression T.obj.Index, 0 ≤ Q.r .unit (.tensor u u.dual) (D.coev (T.word D u)) ∧
    0 ≤ Q.r .unit (.tensor u.dual u) (D.coevR (T.word D u))
  minimum : ∀ {n} (u : Fin n → Expression T.obj.Index),
    SumMinimum (T.word D) Q.r u (.sum u) (biproduct.ι fun i => T.word D (u i))
      (biproduct.π fun i => T.word D (u i))

section Minima

variable {T D F} {c₀ : ℝ} {Q : WordNorms T D F c₀}

theorem WordNorms.sum_minimum (Q : WordNorms T D F c₀) {n}
    (u : Fin n → Expression T.obj.Index)
    (inc : ∀ i, 0 ≤ Q.r (u i) (.sum u) (biproduct.ι (fun i => T.word D (u i)) i))
    (proj : ∀ i, 0 ≤ Q.r (.sum u) (u i) (biproduct.π (fun i => T.word D (u i)) i)) :
    SumMinimum (T.word D) Q.r u (.sum u) (biproduct.ι fun i => T.word D (u i))
      (biproduct.π fun i => T.word D (u i)) :=
  Fusion.sum_minimum Q.norm Q.comp biproduct.total inc proj

theorem WordNorms.Integral.inc [BraidedCategory 𝒦] (h : Q.Integral) {n}
    (u : Fin n → Expression T.obj.Index) (i : Fin n) :
    0 ≤ Q.r (u i) (.sum u) (biproduct.ι (fun i => T.word D (u i)) i) := by
  rw [(h.minimum u).target]
  apply Finset.le_inf
  intro j _
  by_cases hij : i = j
  · subst j
    rw [biproduct.ι_π_self]
    exact h.ident _
  · rw [biproduct.ι_π_ne _ hij,(Q.norm _ _).zero]
    exact le_top

theorem WordNorms.Integral.proj [BraidedCategory 𝒦] (h : Q.Integral) {n}
    (u : Fin n → Expression T.obj.Index) (i : Fin n) :
    0 ≤ Q.r (.sum u) (u i) (biproduct.π (fun i => T.word D (u i)) i) := by
  rw [(h.minimum u).source]
  apply Finset.le_inf
  intro j _
  by_cases hji : j = i
  · subst j
    rw [biproduct.ι_π_self]
    exact h.ident _
  · rw [biproduct.ι_π_ne _ hji,(Q.norm _ _).zero]
    exact le_top

omit [Preadditive 𝒦] [MonoidalCategory 𝒦] [HasFiniteBiproducts 𝒦] [Linear (Local p) 𝒦] in
theorem traceK_comm (F : 𝒦 ⥤ Center (RepCat (Local p) H)) {X Y : 𝒦}
    (f : X ⟶ Y) (g : Y ⟶ X) : traceK F (f ≫ g) = traceK F (g ≫ f) := by
  rw [traceK,traceK,Functor.map_comp,Functor.map_comp]
  exact Matrix.trace_mul_comm (RepCat.mat (F.map g).f) (RepCat.mat (F.map f).f)

theorem WordNorms.gap (Q : WordNorms T D F c₀) (u v : Expression T.obj.Index)
    [Module.Finite (Local p) (T.word D u ⟶ T.word D v)]
    (e : (T.word D v ⟶ T.word D u) ≃ₗ[Local p] Dual (Local p) (T.word D u ⟶ T.word D v))
    (he : ∀ g f, e g f = traceK F (f ≫ g)) : PairingGap (ν p) (Q.r u v) (Q.r v u) e c₀ :=
  gap_of_trace_minimum (Q.norm u v) (local_balls p) (ν_surjective p) e
    (fun g f => (he g f).trans (traceK_comm F f g)) (Q.norm v u) (Q.sharp v u)

theorem WordNorms.faithful (Q : WordNorms T D F c₀)
    [(F ⋙ Center.forget (RepCat (Local p) H)).Additive] : F.Faithful := by
  let G := F ⋙ Center.forget (RepCat (Local p) H)
  have atom (i j : S) (a : T.obj i ⟶ T.obj j) (ha : G.map a = 0) : a = 0 := by
    refine (Q.sharp (.atom (T.obj.simple i)) (.atom (T.obj.simple j))).detect
      (Q.norm _ _) (Q.norm _ _) WithTop.coe_ne_top a ?_
    intro g
    change Matrix.trace (RepCat.mat (G.map (a ≫ g))) = 0
    rw [Functor.map_comp,ha,Limits.zero_comp,RepCat.mat_zero,Matrix.trace_zero]
  have detect {X Y : 𝒦} (f : X ⟶ Y) (hf : G.map f = 0) : f = 0 := by
    obtain ⟨m,e,q,hX⟩ := T.split X
    obtain ⟨n,d,r,hY⟩ := T.split Y
    have col (i : S) (a : Fin (m i)) : e i a ≫ f = 0 := by
      rw [← Category.comp_id (e i a ≫ f),← hY]
      simp only [Preadditive.comp_sum]
      refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun b _ => ?_
      have cut := atom i j ((e i a ≫ f) ≫ r j b) (by
        rw [Functor.map_comp,Functor.map_comp,hf,Limits.comp_zero,Limits.zero_comp])
      rw [← Category.assoc,cut,Limits.zero_comp]
    rw [← Category.id_comp f,← hX]
    simp only [Preadditive.sum_comp,Category.assoc,col,Limits.comp_zero,
      Finset.sum_const_zero]
  let : G.Faithful := ⟨fun {_ _ f g} h => sub_eq_zero.mp
    (detect (f - g) (by rw [Functor.map_sub,h,sub_self]))⟩
  exact Functor.Faithful.of_comp F (Center.forget (RepCat (Local p) H))

end Minima

variable [F.Faithful] [(F ⋙ Center.forget (RepCat (Local p) H)).Additive]
  [(F ⋙ Center.forget (RepCat (Local p) H)).Linear (Local p)]
variable {T D F} {c₀ : ℝ} (Q : WordNorms T D F c₀)
local notation "𝓘" => Model.interpret T D F

section
variable [F.Monoidal]

/-- The norms in coordinates. -/
def WordNorms.central :
    Fus.Central (homs b hb T D F) (p ^ (LeanK6.Statements.exists_power p c₀).choose) where
  hN := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  r u v := Q.r (𝓘 u).word (𝓘 v).word ∘ (homEquiv T D F u v).symm
  norm u v := (Q.norm _ _).pullback (homEquiv T D F u v).symm.toLinearMap
    (homEquiv T D F u v).symm.injective
  gap u v e he := by
    let i := homEquiv (b := b) (hb := hb) T D F u v
    let j := homEquiv (b := b) (hb := hb) T D F v u
    let e' : (T.word D (𝓘 v).word ⟶ T.word D (𝓘 u).word) ≃ₗ[Local p]
      Dual (Local p) (T.word D (𝓘 u).word ⟶ T.word D (𝓘 v).word) := j.trans (e.trans i.dualMap)
    have : Module.Finite (Local p) (T.word D (𝓘 u).word ⟶ T.word D (𝓘 v).word) :=
      Module.Finite.equiv i.symm
    have h := Q.gap _ _ e' (fun g f => (he (j g) (i f)).trans (trace_val F _ _ g f))
    have h' : PairingGap (ν p) (Q.r (𝓘 u).word (𝓘 v).word) (Q.r (𝓘 v).word (𝓘 u).word)
        (j.trans (e.trans i.dualMap)) (ν p (((p ^ (LeanK6.Statements.exists_power p c₀).choose : ℕ) :
          Local p)^2)) :=
      ⟨h.lower,fun y => (h.upper y).trans
        (add_le_add_left (LeanK6.Statements.exists_power p c₀).choose_spec _)⟩
    exact gap_transport (Q.norm _ _)
      (fun x r h => local_spherical p x r h) (ν_surjective p) i j e h'
  comp u v w g f := by
    obtain ⟨g,rfl⟩ := (homEquiv T D F v w).surjective g
    obtain ⟨f,rfl⟩ := (homEquiv T D F u v).surjective f
    have h : (⟨_,(homs b hb T D F).comp (homEquiv T D F v w g).property
        (homEquiv T D F u v f).property⟩ : (homs b hb T D F).hom u w) = homEquiv T D F u w (f ≫ g) :=
      Subtype.ext (val_comp _ _ _ f g).symm
    rw [h]
    simp only [Function.comp_apply,LinearEquiv.symm_apply_apply]
    exact Q.comp _ _ _ f g
  tensor u v w z f g := by
    obtain ⟨f,rfl⟩ := (homEquiv T D F u v).surjective f
    obtain ⟨g,rfl⟩ := (homEquiv T D F w z).surjective g
    have h : (⟨_,(homs b hb T D F).tensor (homEquiv T D F u v f).property
        (homEquiv T D F w z g).property⟩ : (homs b hb T D F).hom (u.tensor w) (v.tensor z)) =
          homEquiv T D F (u.tensor w) (v.tensor z) (f ⊗ₘ g) :=
      Subtype.ext (val_tensor _ _ _ _ f g).symm
    rw [h]
    simp only [Function.comp_apply,LinearEquiv.symm_apply_apply]
    exact Q.tensor _ _ _ _ f g
end
end Norms
end LeanK6.Statements.Fusion
