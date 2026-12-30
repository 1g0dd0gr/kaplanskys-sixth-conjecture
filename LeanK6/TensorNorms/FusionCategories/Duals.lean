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
public import LeanK6.TensorNorms.FusionCategories.DirectSums

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5500

namespace LeanK6.Divisibility.General
open CategoryTheory MonoidalCategory Matrix Module
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double
open LeanK6.IntegralTensors.RegularMeridian LeanK6.Statements.Fusion
open scoped Kronecker

variable {K H ι : Type} [Field K] [Ring H] [HopfAlgebra K H] [Fintype ι] [DecidableEq ι]
  {t : Table ι} (b : Basis ι K H) (hb : Fits b t)
  (hs : Function.Involutive (HopfAlgebra.antipode K (A := H)))

attribute [local implicit_reducible] Letter.tensor Letter.empty LeanK6.Flag.TensorSlots.State.contra

section Pair
variable {b hb} {X Y : Center (RepCat K H)} {U V : Letter.{0} t (read b)}
  (u : LeanK6.Simple.Iso (img b hb (F K H) X) U)
  (v : LeanK6.Simple.Iso (img b hb (F K H) Y) V)

@[instance_reducible] def pairing (c : Maps (Simple.unit b hb) (Simple.tensor b hb U V))
    (h : Maps (Simple.tensor b hb V U) (Simple.unit b hb))
    (h₁ : ∀ x x', ∑ j, c.val (x,j) () * h.val () (j,x') = (1 : Matrix U.V U.V K) x x')
    (h₂ : ∀ y y', ∑ j, h.val () (y',j) * c.val (j,y) () = (1 : Matrix V.V V.V K) y y') :
    ExactPairing X Y where
  coevaluation' := fromMat isoU (isoT u v) c
  evaluation' := fromMat (isoT v u) isoU h
  coevaluation_evaluation' := by
    apply val_ext (isoT v isoU) (isoT isoU v)
    rw [val_comp _ (isoT v (isoT u v)),val_comp _ (isoT (isoT v u) v),val_whisker_right,
      val_whisker_left,val_assoc_inv,val_comp _ v,val_right,val_left_inv,
      val_fromMat,val_fromMat,Matrix.mul_assoc]
    ext ⟨⟨⟩,y⟩ ⟨y',⟨⟩⟩
    rw [snake₂,h₂,perm_left]
    simp [perm,Matrix.one_apply]
  evaluation_coevaluation' := by
    apply val_ext (isoT isoU u) (isoT u isoU)
    rw [val_comp _ (isoT (isoT u v) u),val_comp _ (isoT u (isoT v u)),val_whisker_right,
      val_whisker_left,val_assoc,val_comp _ u,val_left,val_right_inv,
      val_fromMat,val_fromMat,Matrix.mul_assoc]
    ext ⟨x,⟨⟩⟩ ⟨⟨⟩,x'⟩
    rw [snake₁,h₁,perm_left]
    simp [perm,Matrix.one_apply]

end Pair

section
variable (K : Type) [Field K] (A : Type) [Fintype A] [DecidableEq A]
theorem cup_cap (x x' : A) :
    ∑ i, Duality.cup K A (x,i) () * Duality.cap K A () (i,x') = (1 : Matrix A A K) x x' := by
  simp [Duality.cup,Duality.cap,Matrix.one_apply]
theorem cap_cup (x x' : A) :
    ∑ i, Duality.cap K A () (x',i) * Duality.cup K A (i,x) () = (1 : Matrix A A K) x x' := by
  simpa only [Matrix.one_apply,eq_comm,Duality.cup,Matrix.transpose_apply] using cup_cap K A x' x
end

variable (Z : Center (RepCat K H))

abbrev asLetter := img b hb (F K H) Z

abbrev dualZ := center b hb hs (Simple.dual b hb hs (asLetter b hb Z))

abbrev onDual : Simple.Iso (img b hb (F K H) (dualZ b hb hs Z))
    (Simple.dual b hb hs (asLetter b hb Z)) := centerIso b hb hs _

def duals : TwoSided (Center (RepCat K H)) where
  dual := dualZ b hb hs
  left X :=
    let U := asLetter b hb X
    let m : Simple.Legal b hb hs := LeanK6.AllWords.legal b hb hs
    pairing (X := X) (b := b) (hb := hb) (Simple.Iso.refl U) (onDual b hb hs X)
      ⟨_,m (.cupLeft (.atom U))⟩ ⟨_,m (.capLeft (.atom U))⟩ (cup_cap K U.V) (cap_cup K U.V)
  right X :=
    let U := asLetter b hb X
    let m : Simple.Legal b hb hs := LeanK6.AllWords.legal b hb hs
    pairing (Y := X) (b := b) (hb := hb) (onDual b hb hs X) (Simple.Iso.refl U)
      ⟨_,m (.cup (.atom U))⟩ ⟨_,m (.cap (.atom U))⟩ (cup_cap K U.V) (cap_cup K U.V)

theorem spherical : (duals b hb hs).Spherical (F K H) := by
  intro X x y
  rw [← pairingMat_val (b := b) (hb := hb),← pairingMat_val (b := b) (hb := hb)]
  let u := Simple.Iso.refl (asLetter b hb X)
  let v := onDual b hb hs X
  have h₁ : valP u v ((duals b hb hs).evR X) = Duality.cap K (asLetter b hb X).V :=
    val_fromMat (isoT u v) isoU _
  have h₂ : valP v u ((duals b hb hs).ev X) = Duality.cap K (asLetter b hb X).V :=
    val_fromMat (isoT v u) isoU _
  change valP u v ((duals b hb hs).evR X) () (x,y) = valP v u ((duals b hb hs).ev X) () (y,x)
  rw [h₁,h₂]
  have h (i j : (asLetter b hb X).V) : Duality.cap K (asLetter b hb X).V () (i,j) =
      Duality.cap K (asLetter b hb X).V () (j,i) := by simp [Duality.cap,Matrix.one_apply,eq_comm]
  exact h x y

end LeanK6.Divisibility.General
