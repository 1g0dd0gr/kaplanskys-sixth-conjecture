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

public import LeanK6.TensorNorms.FusionNorms.Half
public import LeanK6.TensorNorms.FusionNorms.Calculus
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Linear.LinearFunctor

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # A braided functor K → Z(C) in coordinates

For a morphism f of K and coordinates U, V of the images of its source and target, `val` is the
matrix of F(f). The images of the structural maps of K are the structural maps of Rep D(H).
-/
noncomputable section
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 140000

namespace LeanK6.Statements.Fusion
open CategoryTheory MonoidalCategory Matrix Module
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double
open LeanK6.Flag.TensorSlots LeanK6.Simple
open scoped Kronecker
attribute [local implicit_reducible] Letter.tensor Letter.empty LeanK6.Flag.TensorSlots.State.contra
  LeanK6.Flag.TensorSlots.State.sumWord

universe v u
variable {L H ι : Type} [Field L] [Ring H] [HopfAlgebra L H] [Fintype ι] [DecidableEq ι]
  {t : Table ι} (b : Basis ι L H) (hb : Fits b t)

theorem mat_comp_f {Z W T : Center (RepCat L H)} (f : Z ⟶ W) (g : W ⟶ T) :
    RepCat.mat (f ≫ g).f = RepCat.mat g.f * RepCat.mat f.f := rfl

/-- An isomorphism of Z(C) as an isomorphism of Yetter–Drinfeld modules. -/
def centerIso {Z W : Center (RepCat L H)} (e : Z ≅ W) :
    LeanK6.Simple.Iso (letterOf b hb Z) (letterOf b hb W) where
  f := RepCat.mat e.hom.f
  g := RepCat.mat e.inv.f
  hf := center_maps b hb e.hom
  hg := center_maps b hb e.inv
  fg := congrArg (fun x : W ⟶ W => RepCat.mat x.f) e.inv_hom_id
  gf := congrArg (fun x : Z ⟶ Z => RepCat.mat x.f) e.hom_inv_id

def kronIso {X Y U V : Letter.{0} t (read b)} (e : LeanK6.Simple.Iso X U)
    (e' : LeanK6.Simple.Iso Y V) : LeanK6.Simple.Iso
      (Letter.tensor b hb (read_valid b hb) X Y) (Letter.tensor b hb (read_valid b hb) U V) where
  f := e.f ⊗ₖ e'.f
  g := e.g ⊗ₖ e'.g
  hf := Maps.tensor b hb e.hf e'.hf
  hg := Maps.tensor b hb e.hg e'.hg
  fg := by rw [← Matrix.mul_kronecker_mul,e.fg,e'.fg,Matrix.one_kronecker_one]
  gf := by rw [← Matrix.mul_kronecker_mul,e.gf,e'.gf,Matrix.one_kronecker_one]

variable {𝒦 : Type u} [Category.{v} 𝒦] (F : 𝒦 ⥤ Center (RepCat L H))

/-- The image of an object of K as a Yetter–Drinfeld module. -/
abbrev img (X : 𝒦) : Letter.{0} t (read b) := letterOf b hb (F.obj X)

/-- The matrix of F(f). -/
def mapMat {X Y : 𝒦} (f : X ⟶ Y) : Matrix (img b hb F Y).V (img b hb F X).V L :=
  RepCat.mat (F.map f).f

variable {b hb F}
section Val
variable {X Y Z : 𝒦} {U V W : Letter.{0} t (read b)} (e : LeanK6.Simple.Iso (img b hb F X) U)
  (e' : LeanK6.Simple.Iso (img b hb F Y) V) (e'' : LeanK6.Simple.Iso (img b hb F Z) W)

/-- The matrix of F(f) in the coordinates e, e'. -/
def val (f : X ⟶ Y) : Matrix V.V U.V L := e'.f * mapMat b hb F f * e.g

theorem val_maps (f : X ⟶ Y) : val e e' f ∈ Maps U V :=
  Maps.comp (Maps.comp e'.hf (center_maps b hb (F.map f))) e.hg

theorem val_id : val e e (𝟙 X) = 1 := by
  have h : mapMat b hb F (𝟙 X) = 1 := by rw [mapMat,F.map_id]; rfl
  rw [val,h]
  exact (congrArg (· * e.g) (Matrix.mul_one e.f)).trans e.fg

theorem val_comp (f : X ⟶ Y) (g : Y ⟶ Z) : val e e'' (f ≫ g) = val e' e'' g * val e e' f := by
  have h : mapMat b hb F (f ≫ g) = mapMat b hb F g * mapMat b hb F f := by rw [mapMat,F.map_comp]; rfl
  have k : e'.g * (e'.f * mapMat b hb F f) = mapMat b hb F f := by
    rw [← Matrix.mul_assoc,e'.gf]; exact Matrix.one_mul _
  calc
    _ = e''.f * mapMat b hb F g * (mapMat b hb F f * e.g) := by
      rw [val,h]; simp only [Matrix.mul_assoc]
    _ = e''.f * mapMat b hb F g * (e'.g * (e'.f * mapMat b hb F f) * e.g) := by rw [k]
    _ = _ := by simp only [val,Matrix.mul_assoc]

theorem val_inv (i : X ≅ Y) {M : Matrix V.V U.V L} {N : Matrix U.V V.V L}
    (h : val e e' i.hom = M) (k : M * N = 1) : val e' e i.inv = N := by
  have c : val e' e i.inv * M = 1 := by rw [← h,← val_comp,i.hom_inv_id,val_id]
  rw [← Matrix.mul_one (val e' e i.inv),← k,← Matrix.mul_assoc,c,Matrix.one_mul]

variable [Preadditive 𝒦] [Linear L 𝒦]
  [(F ⋙ Center.forget (RepCat L H)).Additive] [(F ⋙ Center.forget (RepCat L H)).Linear L]

/-- `val` as a linear map. -/
def valLin : (X ⟶ Y) →ₗ[L] Matrix V.V U.V L where
  toFun := val e e'
  map_add' f g := by
    have h : mapMat b hb F (f + g) = mapMat b hb F f + mapMat b hb F g :=
      congrArg RepCat.mat ((F ⋙ Center.forget (RepCat L H)).map_add (f := f) (g := g))
    rw [val,h]
    exact (congrArg (· * e.g) (Matrix.mul_add e'.f _ _)).trans (Matrix.add_mul _ _ _)
  map_smul' c f := by
    have h : mapMat b hb F (c • f) = c • mapMat b hb F f :=
      congrArg RepCat.mat ((F ⋙ Center.forget (RepCat L H)).map_smul c f)
    rw [val,h]
    exact (congrArg (· * e.g) (Matrix.mul_smul e'.f c _)).trans (Matrix.smul_mul c _ _)

theorem valLin_injective [F.Faithful] : Function.Injective (valLin e e') := by
  intro f g h
  replace h : val e e' f = val e e' g := h
  apply F.map_injective
  apply Center.ext
  apply RepCat.hom_ext
  have k (f : X ⟶ Y) : e'.g * val e e' f * e.f = mapMat b hb F f := by
    have k₁ : e'.g * (e'.f * mapMat b hb F f) = mapMat b hb F f := by
      rw [← Matrix.mul_assoc,e'.gf]; exact Matrix.one_mul _
    calc
      _ = e'.g * (e'.f * mapMat b hb F f) * (e.g * e.f) := by simp only [val,Matrix.mul_assoc]
      _ = _ := by rw [k₁,e.gf]; exact Matrix.mul_one _
  exact (k f).symm.trans ((congrArg (fun m => e'.g * m * e.f) h).trans (k g))
end Val

section Monoidal
open Functor.LaxMonoidal Functor.OplaxMonoidal
variable [MonoidalCategory 𝒦] [F.Monoidal]
  {X Y Z X' Y' : 𝒦} {U V W U' V' : Letter.{0} t (read b)}
  (e : LeanK6.Simple.Iso (img b hb F X) U) (e' : LeanK6.Simple.Iso (img b hb F Y) V)
  (e'' : LeanK6.Simple.Iso (img b hb F Z) W)
  (k : LeanK6.Simple.Iso (img b hb F X') U') (k' : LeanK6.Simple.Iso (img b hb F Y') V')

variable (b hb F) in
/-- The matrix of F(X) ⊗ F(Y) → F(X ⊗ Y). -/
def muM (X Y : 𝒦) : Matrix (img b hb F (X ⊗ Y)).V ((img b hb F X).V × (img b hb F Y).V) L :=
  RepCat.mat (μ F X Y).f

variable (b hb F) in
/-- The matrix of F(X ⊗ Y) → F(X) ⊗ F(Y). -/
def deltaM (X Y : 𝒦) : Matrix ((img b hb F X).V × (img b hb F Y).V) (img b hb F (X ⊗ Y)).V L :=
  RepCat.mat (δ F X Y).f

variable (b hb F) in
/-- The matrix of 1 → F(1). -/
def epsM : Matrix (img b hb F (𝟙_ 𝒦)).V Unit L := RepCat.mat (ε F).f

variable (b hb F) in
/-- The matrix of F(1) → 1. -/
def etaM : Matrix Unit (img b hb F (𝟙_ 𝒦)).V L := RepCat.mat (η F).f

theorem mu_delta (X Y : 𝒦) : muM b hb F X Y * deltaM b hb F X Y = 1 :=
  congrArg (fun x : F.obj (X ⊗ Y) ⟶ F.obj (X ⊗ Y) => RepCat.mat x.f) (Functor.Monoidal.δ_μ F X Y)

theorem delta_mu (X Y : 𝒦) : deltaM b hb F X Y * muM b hb F X Y = 1 :=
  congrArg (fun x : F.obj X ⊗ F.obj Y ⟶ F.obj X ⊗ F.obj Y => RepCat.mat x.f)
    (Functor.Monoidal.μ_δ F X Y)

theorem eps_eta : epsM b hb F * etaM b hb F = 1 :=
  congrArg (fun x : F.obj (𝟙_ 𝒦) ⟶ F.obj (𝟙_ 𝒦) => RepCat.mat x.f) (Functor.Monoidal.η_ε F)

theorem eta_eps : etaM b hb F * epsM b hb F = 1 :=
  congrArg (fun x : 𝟙_ (Center (RepCat L H)) ⟶ 𝟙_ (Center (RepCat L H)) => RepCat.mat x.f)
    (Functor.Monoidal.ε_η F)

variable (b hb F) in
def deltaIso (X Y : 𝒦) : LeanK6.Simple.Iso (img b hb F (X ⊗ Y))
    (Letter.tensor b hb (read_valid b hb) (img b hb F X) (img b hb F Y)) where
  f := deltaM b hb F X Y
  g := muM b hb F X Y
  hf := by
    rw [← Matrix.one_mul (deltaM b hb F X Y)]
    exact Maps.comp (tensorIso b hb _ _).hf (center_maps b hb (δ F X Y))
  hg := by
    rw [← Matrix.mul_one (muM b hb F X Y)]
    exact Maps.comp (center_maps b hb (μ F X Y)) (tensorIso b hb _ _).hg
  fg := delta_mu X Y
  gf := mu_delta X Y

/-- Coordinates of F(X ⊗ Y). -/
def isoT : LeanK6.Simple.Iso (img b hb F (X ⊗ Y)) (Letter.tensor b hb (read_valid b hb) U V) :=
  (deltaIso b hb F X Y).trans (kronIso b hb e e')

/-- Coordinates of F(1). -/
def isoU : LeanK6.Simple.Iso (img b hb F (𝟙_ 𝒦)) (Letter.empty b hb (read_valid b hb)) where
  f := etaM b hb F
  g := epsM b hb F
  hf := by
    rw [← Matrix.one_mul (etaM b hb F)]
    exact Maps.comp (unitIso b hb).hf (center_maps b hb (η F))
  hg := by
    rw [← Matrix.mul_one (epsM b hb F)]
    exact Maps.comp (center_maps b hb (ε F)) (unitIso b hb).hg
  fg := eta_eps
  gf := eps_eta

theorem isoT_f : (isoT e e').f = (e.f ⊗ₖ e'.f) * deltaM b hb F X Y := rfl
theorem isoT_g : (isoT e e').g = muM b hb F X Y * (e.g ⊗ₖ e'.g) := rfl

/-- To compute a matrix in the coordinates e ⊗ e', it is enough to compute it after μ. -/
theorem val_of_mu {f : X ⊗ Y ⟶ Z} {M : Matrix W.V (U.V × V.V) L}
    (h : e''.f * mapMat b hb F f * muM b hb F X Y = M * (e.f ⊗ₖ e'.f)) :
    val (isoT e e') e'' f = M := by
  have c : (e.f ⊗ₖ e'.f) * (e.g ⊗ₖ e'.g) = 1 := by
    rw [← Matrix.mul_kronecker_mul,e.fg,e'.fg,Matrix.one_kronecker_one]
  rw [val,isoT_g,← Matrix.mul_assoc,h]
  exact (Matrix.mul_assoc M (e.f ⊗ₖ e'.f) (e.g ⊗ₖ e'.g)).trans
    ((congrArg (M * ·) c).trans (Matrix.mul_one M))

theorem val_tensor (f : X ⟶ X') (g : Y ⟶ Y') :
    val (isoT e e') (isoT k k') (f ⊗ₘ g) = val e k f ⊗ₖ val e' k' g := by
  apply val_of_mu
  have n : mapMat b hb F (f ⊗ₘ g) * muM b hb F X Y =
      muM b hb F X' Y' * (mapMat b hb F f ⊗ₖ mapMat b hb F g) :=
    congrArg (fun x : F.obj X ⊗ F.obj Y ⟶ F.obj (X' ⊗ Y') => RepCat.mat x.f)
      (μ_natural F f g).symm
  have q {A A' B : Letter.{0} t (read b)} (i : LeanK6.Simple.Iso A A') (m : Matrix B.V A.V L) :
      m * i.g * i.f = m := by rw [Matrix.mul_assoc,i.gf,Matrix.mul_one]
  calc
    _ = (k.f ⊗ₖ k'.f) * deltaM b hb F X' Y' * (mapMat b hb F (f ⊗ₘ g) * muM b hb F X Y) := by
      rw [isoT_f]; exact Matrix.mul_assoc _ _ _
    _ = (k.f ⊗ₖ k'.f) * (deltaM b hb F X' Y' * muM b hb F X' Y') *
        (mapMat b hb F f ⊗ₖ mapMat b hb F g) := by rw [n]; simp only [Matrix.mul_assoc]
    _ = (k.f * mapMat b hb F f) ⊗ₖ (k'.f * mapMat b hb F g) := by
      rw [delta_mu,Matrix.mul_kronecker_mul]; exact congrArg (· * _) (Matrix.mul_one _)
    _ = _ := by
      rw [← Matrix.mul_kronecker_mul]
      exact (congrArg₂ (· ⊗ₖ ·) (q e _) (q e' _)).symm

/-- Associators. -/
theorem val_assoc : val (isoT (isoT e e') e'') (isoT e (isoT e' e'')) (α_ X Y Z).hom =
    perm L (Equiv.prodAssoc U.V V.V W.V) := by
  apply val_of_mu
  have n : mapMat b hb F (α_ X Y Z).hom * muM b hb F (X ⊗ Y) Z * (muM b hb F X Y ⊗ₖ
      (1 : Matrix (img b hb F Z).V (img b hb F Z).V L)) =
      muM b hb F X (Y ⊗ Z) * ((1 : Matrix (img b hb F X).V (img b hb F X).V L) ⊗ₖ
        muM b hb F Y Z) *
          perm L (Equiv.prodAssoc (img b hb F X).V (img b hb F Y).V (img b hb F Z).V) := by
    have h := congrArg (fun x : (F.obj X ⊗ F.obj Y) ⊗ F.obj Z ⟶ F.obj (X ⊗ Y ⊗ Z) =>
      RepCat.mat x.f) (associativity F X Y Z)
    exact h
  have k : (e.f ⊗ₖ ((e'.f ⊗ₖ e''.f) * deltaM b hb F Y Z)) * deltaM b hb F X (Y ⊗ Z) *
      (muM b hb F X (Y ⊗ Z) * ((1 : Matrix (img b hb F X).V (img b hb F X).V L) ⊗ₖ
        muM b hb F Y Z)) = e.f ⊗ₖ (e'.f ⊗ₖ e''.f) := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (deltaM b hb F X (Y ⊗ Z)),delta_mu,Matrix.one_mul,
      ← Matrix.mul_kronecker_mul,Matrix.mul_assoc,delta_mu,Matrix.mul_one,Matrix.mul_one]
  have m : (muM b hb F X Y ⊗ₖ (1 : Matrix (img b hb F Z).V (img b hb F Z).V L)) *
      (deltaM b hb F X Y ⊗ₖ (1 : Matrix (img b hb F Z).V (img b hb F Z).V L)) = 1 := by
    rw [← Matrix.mul_kronecker_mul,mu_delta,Matrix.one_mul,Matrix.one_kronecker_one]
  have r : (perm L (Equiv.prodAssoc U.V V.V W.V) *
      (((e.f ⊗ₖ e'.f) * deltaM b hb F X Y) ⊗ₖ e''.f) : Matrix (U.V × V.V × W.V) _ L) =
      (e.f ⊗ₖ (e'.f ⊗ₖ e''.f)) *
        perm L (Equiv.prodAssoc (img b hb F X).V (img b hb F Y).V (img b hb F Z).V) *
          (deltaM b hb F X Y ⊗ₖ (1 : Matrix (img b hb F Z).V (img b hb F Z).V L)) := by
    rw [show (e.f ⊗ₖ (e'.f ⊗ₖ e''.f)) *
        perm L (Equiv.prodAssoc (img b hb F X).V (img b hb F Y).V (img b hb F Z).V) =
        perm L (Equiv.prodAssoc U.V V.V W.V) * ((e.f ⊗ₖ e'.f) ⊗ₖ e''.f) from
          (RepCat.assoc_natural e.f e'.f e''.f).symm,Matrix.mul_assoc,
      ← Matrix.mul_kronecker_mul,Matrix.mul_one]
  refine Eq.trans ?_ r.symm
  rw [← k,Matrix.mul_assoc _ _ (perm L _),← n]
  simp only [Matrix.mul_assoc]
  rw [m,Matrix.mul_one]
  simp only [isoT_f,Matrix.mul_assoc]

theorem perm_perm {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (i : A ≃ B) : perm L i * perm L i.symm = 1 :=
  LeanK6.IntegralTensors.RegularMeridian.Rep.shift_shift i.symm

theorem val_assoc_inv : val (isoT e (isoT e' e'')) (isoT (isoT e e') e'') (α_ X Y Z).inv =
    perm L (Equiv.prodAssoc U.V V.V W.V).symm :=
  val_inv _ _ _ (val_assoc e e' e'') (perm_perm _)

/-- Unitors. -/
theorem val_left : val (isoT isoU e) e (λ_ X).hom = perm L (Equiv.punitProd U.V) := by
  apply val_of_mu
  have n : mapMat b hb F (λ_ X).hom * muM b hb F (𝟙_ 𝒦) X * (epsM b hb F ⊗ₖ
      (1 : Matrix (img b hb F X).V (img b hb F X).V L)) =
        perm L (Equiv.punitProd (img b hb F X).V) :=
    (congrArg (fun x : 𝟙_ (Center (RepCat L H)) ⊗ F.obj X ⟶ F.obj X => RepCat.mat x.f)
      (left_unitality F X)).symm
  have m : (epsM b hb F ⊗ₖ (1 : Matrix (img b hb F X).V (img b hb F X).V L)) *
      (etaM b hb F ⊗ₖ (1 : Matrix (img b hb F X).V (img b hb F X).V L)) = 1 := by
    rw [← Matrix.mul_kronecker_mul,eps_eta,Matrix.one_mul,Matrix.one_kronecker_one]
  have r : (perm L (Equiv.punitProd U.V) * (etaM b hb F ⊗ₖ e.f) : Matrix U.V _ L) =
      e.f * perm L (Equiv.punitProd (img b hb F X).V) *
        (etaM b hb F ⊗ₖ (1 : Matrix (img b hb F X).V (img b hb F X).V L)) := by
    rw [show e.f * perm L (Equiv.punitProd (img b hb F X).V) =
      perm L (Equiv.punitProd U.V) * ((1 : Matrix Unit Unit L) ⊗ₖ e.f) from
        (RepCat.left_natural e.f).symm,Matrix.mul_assoc,← Matrix.mul_kronecker_mul,Matrix.mul_one,
          Matrix.one_mul]
  refine Eq.trans ?_ r.symm
  rw [← n]
  simp only [Matrix.mul_assoc]
  rw [m,Matrix.mul_one]

theorem val_right : val (isoT e isoU) e (ρ_ X).hom = perm L (Equiv.prodPUnit U.V) := by
  apply val_of_mu
  have n : mapMat b hb F (ρ_ X).hom * muM b hb F X (𝟙_ 𝒦) *
      ((1 : Matrix (img b hb F X).V (img b hb F X).V L) ⊗ₖ epsM b hb F) =
        perm L (Equiv.prodPUnit (img b hb F X).V) :=
    (congrArg (fun x : F.obj X ⊗ 𝟙_ (Center (RepCat L H)) ⟶ F.obj X => RepCat.mat x.f)
      (right_unitality F X)).symm
  have m : ((1 : Matrix (img b hb F X).V (img b hb F X).V L) ⊗ₖ epsM b hb F) *
      ((1 : Matrix (img b hb F X).V (img b hb F X).V L) ⊗ₖ etaM b hb F) = 1 := by
    rw [← Matrix.mul_kronecker_mul,eps_eta,Matrix.one_mul,Matrix.one_kronecker_one]
  have r : (perm L (Equiv.prodPUnit U.V) * (e.f ⊗ₖ etaM b hb F) : Matrix U.V _ L) =
      e.f * perm L (Equiv.prodPUnit (img b hb F X).V) *
        ((1 : Matrix (img b hb F X).V (img b hb F X).V L) ⊗ₖ etaM b hb F) := by
    rw [show e.f * perm L (Equiv.prodPUnit (img b hb F X).V) =
      perm L (Equiv.prodPUnit U.V) * (e.f ⊗ₖ (1 : Matrix Unit Unit L)) from
        (RepCat.right_natural e.f).symm,Matrix.mul_assoc,← Matrix.mul_kronecker_mul,Matrix.mul_one,
          Matrix.one_mul]
  refine Eq.trans ?_ r.symm
  rw [← n]
  simp only [Matrix.mul_assoc]
  rw [m,Matrix.mul_one]

theorem val_left_inv : val e (isoT isoU e) (λ_ X).inv = perm L (Equiv.punitProd U.V).symm :=
  val_inv _ _ _ (val_left e) (perm_perm _)
theorem val_right_inv : val e (isoT e isoU) (ρ_ X).inv = perm L (Equiv.prodPUnit U.V).symm :=
  val_inv _ _ _ (val_right e) (perm_perm _)
end Monoidal

section Braided
open Functor.LaxMonoidal Functor.OplaxMonoidal
variable [MonoidalCategory 𝒦] [BraidedCategory 𝒦] [F.Braided] {X Y : 𝒦} {U V : Letter.{0} t (read b)}
  (e : LeanK6.Simple.Iso (img b hb F X) U) (e' : LeanK6.Simple.Iso (img b hb F Y) V)

/-- Braidings. -/
theorem val_braid : val (isoT e e') (isoT e' e) (β_ X Y).hom = cross U.A V.R := by
  apply val_of_mu
  have n : mapMat b hb F (β_ X Y).hom * muM b hb F X Y =
      muM b hb F Y X * cross (img b hb F X).A (img b hb F Y).R := by
    rw [← half_letter]
    exact congrArg (fun x : F.obj X ⊗ F.obj Y ⟶ F.obj (Y ⊗ X) => RepCat.mat x.f)
      (Functor.LaxBraided.braided X Y)
  refine Eq.trans ?_ (natural_two e.f e'.f e.hf.2 e'.hf.1)
  rw [Matrix.mul_assoc,n,isoT_f,Matrix.mul_assoc,← Matrix.mul_assoc (deltaM b hb F Y X),delta_mu,
    Matrix.one_mul]
end Braided
end LeanK6.Statements.Fusion
