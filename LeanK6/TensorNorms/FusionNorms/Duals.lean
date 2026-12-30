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

public import LeanK6.TensorNorms.FusionNorms.Braided
public import LeanK6.Divisibility.TensorProducts.CoverSum
public import Mathlib.CategoryTheory.Preadditive.Biproducts

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Duals and direct sums of K in coordinates -/
noncomputable section
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 140000

namespace LeanK6.Statements.Fusion
open CategoryTheory MonoidalCategory Matrix Module Limits
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double
open LeanK6.Flag.TensorSlots LeanK6.Simple
open scoped Kronecker
attribute [local implicit_reducible] Letter.tensor Letter.empty LeanK6.Flag.TensorSlots.State.contra
  LeanK6.Flag.TensorSlots.State.sumWord

universe v u

section Snake
variable {L A B : Type} [Field L] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

theorem snake₁ (h : Matrix Unit (B × A) L) (c : Matrix (A × B) Unit L) (x x' : A) :
    (((1 : Matrix A A L) ⊗ₖ h) * (perm L (Equiv.prodAssoc A B A) *
      (c ⊗ₖ (1 : Matrix A A L)))) (x,()) ((),x') = ∑ v, c (x,v) () * h () (v,x') := by
  rw [Matrix.mul_apply]
  simp only [perm_left]
  simp [Fintype.sum_prod_type,Matrix.one_apply,mul_comm]

theorem snake₂ (h : Matrix Unit (B × A) L) (c : Matrix (A × B) Unit L) (y y' : B) :
    ((h ⊗ₖ (1 : Matrix B B L)) * (perm L (Equiv.prodAssoc B A B).symm *
      ((1 : Matrix B B L) ⊗ₖ c))) ((),y) (y',()) = ∑ v, h () (y',v) * c (v,y) () := by
  rw [Matrix.mul_apply]
  simp only [perm_left]
  simp [Fintype.sum_prod_type,Matrix.one_apply]
end Snake

variable {L H ι : Type} [Field L] [Ring H] [HopfAlgebra L H] [Fintype ι] [DecidableEq ι]
  {t : Table ι} {b : Basis ι L H} {hb : Fits b t}
  {𝒦 : Type u} [Category.{v} 𝒦] {F : 𝒦 ⥤ Center (RepCat L H)}

/-- The inverse of an invertible morphism is a morphism. -/
theorem inverse_maps {A B : Letter.{0} t (read b)} {f : Matrix B.V A.V L} {g : Matrix A.V B.V L}
    (hf : f ∈ Maps A B) (fg : f * g = 1) (gf : g * f = 1) : g ∈ Maps B A := by
  have key {M : Matrix B.V B.V L} {N : Matrix A.V A.V L} (h : f * N = M * f) : g * M = N * g := by
    calc
      g * M = g * (M * f) * g := by rw [Matrix.mul_assoc,Matrix.mul_assoc,fg,Matrix.mul_one]
      _ = _ := by rw [← h,← Matrix.mul_assoc,gf,Matrix.one_mul]
  exact ⟨fun i => key (hf.1 i),fun i => key (hf.2 i)⟩

/-- h : A ⊗ U → 1 gives A → U^*. -/
theorem adj_maps (hs : Function.Involutive (HopfAlgebra.antipode L (A := H)))
    {A U : Letter.{0} t (read b)} {h : Matrix Unit (A.V × U.V) L}
    (hh : h ∈ Maps (Letter.tensor b hb (read_valid b hb) A U)
      (Letter.empty b hb (read_valid b hb))) :
    (Matrix.of fun (i : U.V) j => h () (j,i)) ∈
      Maps A (LeanK6.Flag.TensorSlots.State.contra b hb hs U) :=
  (maps_calculus (b := b) (hb := hb) (Λ := Fus.Labels.ofSimple fun s : Bool => match s with | true => A | false => U)
    hs).adj (.atom true) (.atom false) hh

section Rigid
open Functor.LaxMonoidal Functor.OplaxMonoidal
variable [MonoidalCategory 𝒦] [F.Monoidal]

theorem val_whisker_left {X Y Z : 𝒦} {U V W : Letter.{0} t (read b)}
    (e : LeanK6.Simple.Iso (img b hb F X) U) (e' : LeanK6.Simple.Iso (img b hb F Y) V)
    (e'' : LeanK6.Simple.Iso (img b hb F Z) W) (f : Y ⟶ Z) :
    val (isoT e e') (isoT e e'') (X ◁ f) = (1 : Matrix U.V U.V L) ⊗ₖ val e' e'' f := by
  rw [← id_tensorHom,val_tensor,val_id]

theorem val_whisker_right {X Y Z : 𝒦} {U V W : Letter.{0} t (read b)}
    (e : LeanK6.Simple.Iso (img b hb F X) U) (e' : LeanK6.Simple.Iso (img b hb F Y) V)
    (e'' : LeanK6.Simple.Iso (img b hb F Z) W) (f : Y ⟶ Z) :
    val (isoT e' e) (isoT e'' e) (f ▷ X) = val e' e'' f ⊗ₖ (1 : Matrix U.V U.V L) := by
  rw [← tensorHom_id,val_tensor,val_id]

variable {X Y : 𝒦} (E : ExactPairing X Y) {U V : Letter.{0} t (read b)}
  (e : LeanK6.Simple.Iso (img b hb F X) U) (e' : LeanK6.Simple.Iso (img b hb F Y) V)

theorem zig₁ (x x' : U.V) :
    ∑ v, val isoU (isoT e e') E.coevaluation' (x,v) () *
      val (isoT e' e) isoU E.evaluation' () (v,x') = (1 : Matrix U.V U.V L) x x' := by
  have h := congrArg (val (isoT isoU e) (isoT e isoU)) E.evaluation_coevaluation'
  rw [val_comp _ (isoT (isoT e e') e),val_comp _ (isoT e (isoT e' e)),val_whisker_right,
    val_whisker_left,val_assoc,val_comp _ e,val_left,val_right_inv] at h
  rw [← snake₁]
  refine (congrFun (congrFun ((Matrix.mul_assoc _ _ _).symm.trans h) (x,())) ((),x')).trans ?_
  rw [perm_left]
  simp [perm,Matrix.one_apply]

theorem zig₂ (y y' : V.V) :
    ∑ v, val (isoT e' e) isoU E.evaluation' () (y',v) *
      val isoU (isoT e e') E.coevaluation' (v,y) () = (1 : Matrix V.V V.V L) y y' := by
  have h := congrArg (val (isoT e' isoU) (isoT isoU e')) E.coevaluation_evaluation'
  rw [val_comp _ (isoT e' (isoT e e')),val_comp _ (isoT (isoT e' e) e'),val_whisker_right,
    val_whisker_left,val_assoc_inv,val_comp _ e',val_right,val_left_inv] at h
  rw [← snake₂]
  refine (congrFun (congrFun ((Matrix.mul_assoc _ _ _).symm.trans h) ((),y)) (y',())).trans ?_
  rw [perm_left]
  simp [perm,Matrix.one_apply]

/-- The matrix of a pairing X ⊗ Y → 1. -/
def valP {X Y : 𝒦} {U V : Letter.{0} t (read b)} (e : LeanK6.Simple.Iso (img b hb F X) U)
    (e' : LeanK6.Simple.Iso (img b hb F Y) V) (f : X ⊗ Y ⟶ 𝟙_ 𝒦) : Matrix Unit (U.V × V.V) L :=
  val (isoT e e') isoU f

/-- A change of coordinates in the source of a pairing. -/
theorem val_change {X Y : 𝒦} {U V : Letter.{0} t (read b)}
    (e : LeanK6.Simple.Iso (img b hb F X) U) (e' : LeanK6.Simple.Iso (img b hb F Y) V)
    (f : X ⊗ Y ⟶ 𝟙_ 𝒦) : valP e e' f =
      valP (LeanK6.Simple.Iso.refl _) (LeanK6.Simple.Iso.refl _) f * (e.g ⊗ₖ e'.g) := by
  have h : valP (LeanK6.Simple.Iso.refl (img b hb F X)) (LeanK6.Simple.Iso.refl (img b hb F Y))
      f = etaM b hb F * mapMat b hb F f * (muM b hb F X Y * ((1 : Matrix (img b hb F X).V _ L) ⊗ₖ
        (1 : Matrix (img b hb F Y).V _ L))) := rfl
  have k : valP e e' f = etaM b hb F * mapMat b hb F f * (muM b hb F X Y * (e.g ⊗ₖ e'.g)) := rfl
  rw [h,Matrix.one_kronecker_one,Matrix.mul_one,k]
  simp only [Matrix.mul_assoc]

/-- The value of a pairing X ⊗ Y → 1 of K on a basis of F(X) ⊗ F(Y). -/
def pairingMat (F : 𝒦 ⥤ Center (RepCat L H)) [F.Monoidal] {X Y : 𝒦} (f : X ⊗ Y ⟶ 𝟙_ 𝒦)
    (x : (F.obj X).1.V) (y : (F.obj Y).1.V) : L :=
  RepCat.mat (μ F X Y ≫ F.map f ≫ η F).f () (x,y)

theorem pairingMat_val (X Y : 𝒦) (f : X ⊗ Y ⟶ 𝟙_ 𝒦) (x : (F.obj X).1.V) (y : (F.obj Y).1.V) :
    valP (LeanK6.Simple.Iso.refl (img b hb F X)) (LeanK6.Simple.Iso.refl (img b hb F Y))
      f () (x,y) = pairingMat F f x y := by
  have h : valP (LeanK6.Simple.Iso.refl (img b hb F X)) (LeanK6.Simple.Iso.refl (img b hb F Y))
      f = etaM b hb F * mapMat b hb F f * (muM b hb F X Y * ((1 : Matrix (img b hb F X).V _ L) ⊗ₖ
        (1 : Matrix (img b hb F Y).V _ L))) := rfl
  rw [h,Matrix.one_kronecker_one,Matrix.mul_one]
  rfl
end Rigid

/-- Two-sided duals in K, as in a pivotal category: X^* with evaluations X^* X → 1, X X^* → 1
and coevaluations 1 → X X^*, 1 → X^* X. -/
structure TwoSided (𝒦 : Type u) [Category.{v} 𝒦] [MonoidalCategory 𝒦] where
  dual : 𝒦 → 𝒦
  left : ∀ X, ExactPairing X (dual X)
  right : ∀ X, ExactPairing (dual X) X

namespace TwoSided
variable [MonoidalCategory 𝒦] (D : TwoSided 𝒦)

def ev (X : 𝒦) : D.dual X ⊗ X ⟶ 𝟙_ 𝒦 := (D.left X).evaluation'
def coev (X : 𝒦) : 𝟙_ 𝒦 ⟶ X ⊗ D.dual X := (D.left X).coevaluation'
def evR (X : 𝒦) : X ⊗ D.dual X ⟶ 𝟙_ 𝒦 := (D.right X).evaluation'
def coevR (X : 𝒦) : 𝟙_ 𝒦 ⟶ D.dual X ⊗ X := (D.right X).coevaluation'

/-- F carries the pivotal structure of K to the one of Rep(H), for which the two evaluations
of V are the pairing of V^* and V in the two orders. So the traces of K are ordinary traces. -/
def Spherical (F : 𝒦 ⥤ Center (RepCat L H)) [F.Monoidal] : Prop :=
  ∀ X (x : (F.obj X).1.V) (y : (F.obj (D.dual X)).1.V),
    pairingMat F (D.evR X) x y = pairingMat F (D.ev X) y x

variable [F.Monoidal] (hs : Function.Involutive (HopfAlgebra.antipode L (A := H)))
  {X : 𝒦} {U : Letter.{0} t (read b)} (e : LeanK6.Simple.Iso (img b hb F X) U)

/-- Coordinates of F(X^*), by which the evaluation is the pairing of U^* and U. -/
def isoD : LeanK6.Simple.Iso (img b hb F (D.dual X)) (LeanK6.Flag.TensorSlots.State.contra b hb hs U) :=
  let r := LeanK6.Simple.Iso.refl (img b hb F (D.dual X))
  let f : Matrix U.V (img b hb F (D.dual X)).V L :=
    Matrix.of fun u a => val (isoT r e) isoU (D.ev X) () (a,u)
  let g : Matrix (img b hb F (D.dual X)).V U.V L :=
    Matrix.of fun a u => val isoU (isoT e r) (D.coev X) (u,a) ()
  have fg : f * g = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    refine Eq.trans ?_ ((zig₁ (D.left X) e r j i).trans (by simp [Matrix.one_apply,eq_comm]))
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have gf : g * f = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    refine Eq.trans ?_ ((zig₂ (D.left X) e r i j).trans (by simp [Matrix.one_apply,eq_comm]))
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hf : f ∈ Maps (img b hb F (D.dual X)) (LeanK6.Flag.TensorSlots.State.contra b hb hs U) :=
    adj_maps hs (val_maps (isoT r e) isoU (D.ev X))
  ⟨f,g,hf,inverse_maps hf fg gf,fg,gf⟩

theorem val_ev : valP (D.isoD hs e) e (D.ev X) = Duality.cap L U.V := by
  have h : valP (D.isoD hs e) e (D.ev X) =
      valP (LeanK6.Simple.Iso.refl (img b hb F (D.dual X))) e (D.ev X) *
        ((D.isoD hs e).g ⊗ₖ (1 : Matrix U.V U.V L)) := by
    rw [val_change (LeanK6.Simple.Iso.refl _) e,val_change (D.isoD hs e) e,Matrix.mul_assoc,
      ← Matrix.mul_kronecker_mul,Matrix.mul_one]
    exact congrArg (fun m => valP (LeanK6.Simple.Iso.refl _) (LeanK6.Simple.Iso.refl _) (D.ev X) *
      (m ⊗ₖ e.g)) (Matrix.one_mul (D.isoD hs e).g).symm
  ext i ⟨u,u'⟩
  have k := congrFun (congrFun (D.isoD hs e).fg u') u
  rw [Matrix.mul_apply] at k
  rw [h,Matrix.mul_apply,Fintype.sum_prod_type]
  refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) (k.trans ?_)
  · rw [Finset.sum_eq_single u' (fun z _ hz => by
      rw [Matrix.kronecker_apply,Matrix.one_apply_ne hz,mul_zero,mul_zero])
      (fun h => absurd (Finset.mem_univ _) h),Matrix.kronecker_apply,Matrix.one_apply_eq,mul_one]
    rfl
  · change (1 : Matrix U.V U.V L) u' u = (1 : Matrix U.V U.V L) u u'
    simp [Matrix.one_apply,eq_comm]

theorem val_evR (h : D.Spherical F) :
    valP e (D.isoD hs e) (D.evR X) = Duality.cap L U.V := by
  have k := D.val_ev hs e
  rw [val_change] at k ⊢
  ext i ⟨u,u'⟩
  have k' := congrFun (congrFun k i) (u',u)
  rw [Matrix.mul_apply,Fintype.sum_prod_type] at k' ⊢
  refine Eq.trans ?_ (k'.trans ?_)
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => ?_
    refine congrArg₂ (· * ·) ?_ (mul_comm _ _)
    exact (pairingMat_val _ _ _ _ _).trans ((h X x a).trans (pairingMat_val _ _ _ _ _).symm)
  · change (1 : Matrix U.V U.V L) u' u = (1 : Matrix U.V U.V L) u u'
    simp [Matrix.one_apply,eq_comm]

theorem val_coev : val isoU (isoT e (D.isoD hs e)) (D.coev X) = Duality.cup L U.V := by
  ext ⟨u,u'⟩ i
  have k := zig₁ (D.left X) e (D.isoD hs e) u u'
  refine Eq.trans ?_ k
  have c := D.val_ev hs e
  rw [show val (isoT (D.isoD hs e) e) isoU (D.left X).evaluation' = Duality.cap L U.V from c]
  simp [Duality.cap,Matrix.one_apply]
  rfl

theorem val_coevR (h : D.Spherical F) :
    val isoU (isoT (D.isoD hs e) e) (D.coevR X) = Duality.cup L U.V := by
  ext ⟨u,u'⟩ i
  have k := zig₁ (D.right X) (D.isoD hs e) e u u'
  refine Eq.trans ?_ k
  have c := D.val_evR hs e h
  rw [show val (isoT e (D.isoD hs e)) isoU (D.right X).evaluation' = Duality.cap L U.V from c]
  simp [Duality.cap,Matrix.one_apply]
  rfl
end TwoSided
end LeanK6.Statements.Fusion
