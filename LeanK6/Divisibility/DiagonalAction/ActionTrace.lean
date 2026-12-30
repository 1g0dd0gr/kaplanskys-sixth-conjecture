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
public import LeanK6.Divisibility.DiagonalAction.ActionIteration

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
set_option maxHeartbeats 135000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 5600

section Trace
variable {K H : Type} [Field K] [Ring H] [HopfAlgebra K H]
  (hs : Function.Involutive (HopfAlgebra.antipode K (A := H)))
  {X B : RepCat K H}
local notation "𝓒" => RepCat K H

def leftCoev (B : 𝓒) : 𝟙_ 𝓒 ⟶ B ⊗ dualRep B :=
  RepCat.ofMat (Rep.up K B.V) (Rep.cupLeft B.ρ hs)

def partialTrace (f : X ⊗ B ⟶ B) : X ⟶ 𝟙_ 𝓒 :=
  (ρ_ X).inv ≫ X ◁ leftCoev hs B ≫
    (α_ X B (dualRep B)).inv ≫ f ▷ dualRep B ≫ rightEval hs B

theorem contraction {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (f : Matrix W (V × W) K) (x : V) :
    (Rep.down K W * (f ⊗ₖ (1 : Matrix W W K)) *
      Rep.shift K (Equiv.prodAssoc V W W).symm *
        ((1 : Matrix V V K) ⊗ₖ Rep.up K W) *
          Rep.shift K (Equiv.prodPUnit V).symm) () x = ∑ j, f j (x,j) := by
  rw [Rep.mul_shift,Matrix.mul_apply]
  simp only [Fintype.sum_prod_type,Rep.mul_shift]
  simp [Fintype.sum_prod_type,Rep.down,Rep.up,Matrix.one_apply,Matrix.mul_apply]

theorem partialTrace_mat (f : X ⊗ B ⟶ B) (x : X.V) :
    RepCat.mat (partialTrace hs f) () x = ∑ j, RepCat.mat f j (x,j) := by
  rw [partialTrace,RepCat.mat_comp,RepCat.mat_comp,RepCat.mat_comp,RepCat.mat_comp,
    RepCat.mat_whiskerLeft,RepCat.mat_whiskerRight,RepCat.mat_assoc_inv,RepCat.mat_right_inv]
  exact contraction (V := X.V) (W := B.V) (RepCat.mat f) x

end Trace

section Dimension
variable {K H E : Type} [Field K] [Ring H] [HopfAlgebra K H] [Ring E] [HopfAlgebra K E]
  {n : ℕ} {d : Fin n → ℕ} (b : Basis (BlockIx d) K H) (hb : Fits b (matrixTable d))
  (be : Basis (BlockIx d × BlockIx d) K E) (hbe : Fits be (times (matrixTable d) (matrixTable d)))

theorem diagonal_dimension :
    Fintype.card (diagonal b hb be hbe).V = Module.finrank K H ∧ Fintype.card (diagonal b hb be hbe).V = ∑ i, (d i)^2 :=
  ⟨(Module.finrank_eq_card_basis b).symm,card_blockIx d⟩

end Dimension

variable {p : ℕ} [Fact p.Prime] {H E : Type}
  [Ring H] [HopfAlgebra (Local p) H] [Ring E] [HopfAlgebra (Local p) E]
local notation "K" => Local p
local notation "𝓒" => RepCat (Local p) H

variable {n : ℕ} {d : Fin n → ℕ} (b : Basis (BlockIx d) (Local p) H)
  (hb : Fits b (matrixTable d))
  (hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H)))
  (be : Basis (BlockIx d × BlockIx d) (Local p) E) (hbe : Fits be (times (matrixTable d) (matrixTable d)))
  (he : read be = grid (read b) (cop (read b))) [hd : ∀ i, NeZero (d i)]

local notation "X₀" => input b hb be hbe
local notation "L₀" => operator b hb hs be hbe he

variable (hse : Function.Involutive (HopfAlgebra.antipode (Local p) (A := E)))
  (Y : Tag b hb)

theorem trace_operator :
    RepCat.mat (partialTrace hse (L₀ (word Y))) =
      Matrix.of fun (_ : Unit) x => ptr (orbit (read b) Y.act) x := by
  ext ⟨⟩ x
  rw [partialTrace_mat,operator_word]
  rfl

include hs he in
theorem operator_arrow :
    Flag.TensorSlots.State.good
      ((tagPad be hbe hs he Y).act.tensor (read_valid be hbe) (surface b hb))
      (surface b hb) (Flag.TensorSlots.State.op (orbit (read b) Y.act)) := by
  have h := (mem_arrows be hbe _ _ _).mpr (RepCat.maps (L₀ (word Y)))
  change RepCat.mat (L₀ (word Y)) ∈ arrows
    (toAct be hbe (Rep.pair (X₀ (word Y)).ρ (diagonal b hb be hbe).ρ))
    (toAct be hbe (diagonal b hb be hbe).ρ) at h
  rw [operator_word,toAct_pair,input_act b hb hs be hbe he,diagonal_act] at h
  exact h

include hs he hse in
theorem trace_arrow :
    Flag.TensorSlots.State.good (tagPad be hbe hs he Y).act (Tag.unit be hbe).act
      (Matrix.of fun (_ : Unit) x => ptr (orbit (read b) Y.act) x) := by
  have h := (mem_arrows be hbe _ _ _).mpr (RepCat.maps (partialTrace hse (L₀ (word Y))))
  rw [trace_operator,input_act b hb hs be hbe he,unit_act] at h
  exact h

end LeanK6.Divisibility.DiagonalAction
end
