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
public import LeanK6.Divisibility.DiagonalAction.ActionTransport
public import LeanK6.Divisibility.ProductActions.RDPort

@[expose] public section
noncomputable section
namespace LeanK6.Divisibility.DiagonalAction
open CategoryTheory MonoidalCategory Module
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double
open LeanK6.TraceBounds LeanK6.TraceBounds.External LeanK6.TraceBounds.Plank
open LeanK6.Statements.Fusion LeanK6.IntegralTensors.RegularMeridian LeanK6.RegularTrace
open LeanK6.TraceBounds.Stage LeanK6.Ultra LeanK6.PartialTrace
open scoped Kronecker TensorProduct Matrix
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 5600

variable {p : ℕ} [Fact p.Prime] {H E : Type}
  [Ring H] [HopfAlgebra (Local p) H] [Ring E] [HopfAlgebra (Local p) E]
local notation "K" => Local p
local notation "𝓒" => RepCat (Local p) H

section Words
variable {ι : Type} [Fintype ι] [DecidableEq ι] {t : Table ι}
  {a : Basis ι (Local p) H} {ha : Fits a t}

def word (Y : Tag a ha) : 𝓒 := General.rep a ha Y.act

def wordTensor (Y Z : Tag a ha) : word Y ⊗ word Z ≅ word (Y.prod Z) := by
  refine RepCat.permIso (Equiv.refl (Y.V × Z.V)) ?_
  apply (mem_arrows a ha _ _ _).mp
  change Rep.shift K (Equiv.refl (Y.V × Z.V)) ∈ arrows
    (toAct a ha (Rep.pair (General.rep a ha Y.act).ρ (General.rep a ha Z.act).ρ))
    (toAct a ha (General.rep a ha (Y.prod Z).act).ρ)
  rw [RepCat.shift_refl,toAct_pair,General.rep_act,General.rep_act,General.rep_act]
  exact arrows.ident _

theorem wordTensor_mat (Y Z : Tag a ha) :
    RepCat.mat (wordTensor Y Z).hom = (1 : Matrix (Y.V × Z.V) (Y.V × Z.V) K) :=
  RepCat.shift_refl (Y.V × Z.V)

theorem wordTensor_inv (Y Z : Tag a ha) :
    RepCat.mat (wordTensor Y Z).inv = (1 : Matrix (Y.V × Z.V) (Y.V × Z.V) K) :=
  RepCat.shift_refl (Y.V × Z.V)

theorem unit_act : toAct a ha (𝟙_ 𝓒).ρ = (Tag.unit a ha).act := by
  apply action_unique
  intro i
  change Rep.unit K H (a i) = counit (read a) i • (1 : Matrix Unit Unit K)
  rw [Rep.unit_apply]
  rfl

end Words

variable {n : ℕ} {d : Fin n → ℕ} (b : Basis (BlockIx d) (Local p) H)
  (hb : Fits b (matrixTable d))
  (hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H)))
  (be : Basis (BlockIx d × BlockIx d) (Local p) E) (hbe : Fits be (times (matrixTable d) (matrixTable d)))
  (he : read be = grid (read b) (cop (read b))) [hd : ∀ i, NeZero (d i)]

local notation "B₀" => diagonal b hb be hbe
local notation "X₀" => input b hb be hbe
local notation "L₀" => operator b hb hs be hbe he

variable (X W : Tag be hbe) (Y Z : Tag b hb)

omit hd in
theorem inputIso_wordTensor_mat :
    RepCat.mat (inputIso b hb be hbe (wordTensor Z Y)).hom =
      (1 : Matrix ((Z.V × Y.V) × Z.V × Y.V) ((Z.V × Y.V) × Z.V × Y.V) K) := by
  change RepCat.mat (externalSplit b hb be hbe (wordTensor Z Y).inv (wordTensor Z Y).hom) = _
  rw [split_matrix,wordTensor_mat,wordTensor_inv,Matrix.transpose_one,Matrix.one_kronecker_one]

omit hd in
theorem pairTransport_mat :
    RepCat.mat (pairTransport b hb hs be hbe he (wordTensor Z Y)).hom =
      Rep.shift K (Tile.pack Y.V Z.V) := by
  rw [pairTransport,Iso.trans_hom,RepCat.mat_comp,inputIso_wordTensor_mat,inputTensor_mat]
  exact Matrix.one_mul _

omit hd in
theorem input_act :
    toAct be hbe (X₀ (word Y)).ρ = (tagPad be hbe hs he Y).act := by
  apply action_unique
  intro i
  obtain ⟨a,c⟩ := i
  exact input_basis b hb be hbe Y.act a c

def presentation (P : X.V ≃ Y.V × Y.V)
    (hP : perm K P ∈ arrows X.act (tagPad be hbe hs he Y).act) :
    word X ≅ X₀ (word Y) := by
  refine RepCat.permIso P ?_
  apply (mem_arrows be hbe _ _ _).mp
  change perm K P ∈ arrows (toAct be hbe (General.rep be hbe X.act).ρ)
    (toAct be hbe (X₀ (word Y)).ρ)
  rw [General.rep_act,input_act b hb hs be hbe he]
  exact hP

omit hd in
theorem presentation_mat (P : X.V ≃ Y.V × Y.V)
    (hP : perm K P ∈ arrows X.act (tagPad be hbe hs he Y).act) :
    RepCat.mat (presentation b hb hs be hbe he X Y P hP).hom = Rep.shift K P := rfl

theorem presented_operator (P : X.V ≃ Y.V × Y.V)
    (hP : perm K P ∈ arrows X.act (tagPad be hbe hs he Y).act) :
    RepCat.mat ((presentation b hb hs be hbe he X Y P hP).hom ▷ B₀ ≫ L₀ (word Y)) =
      Flag.TensorSlots.State.op (orbit (read b) Y.act ∘ P) := by
  rw [RepCat.mat_comp,RepCat.mat_whiskerRight,presentation_mat,op_perm]
  exact congrArg (fun a : Matrix (BlockIx d) ((Y.V × Y.V) × BlockIx d) K =>
    a * (Rep.shift K P ⊗ₖ (1 : Matrix (BlockIx d) (BlockIx d) K)))
    (operator_matrix b hb hs be hbe he Y.act)

end LeanK6.Divisibility.DiagonalAction
end
