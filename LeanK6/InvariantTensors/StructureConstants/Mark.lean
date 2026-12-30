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

public import LeanK6.InvariantTensors.StructureConstants.Polynomial
public import LeanK6.InvariantTensors.StructureConstants.Symbol

/-! # The chosen cups and unit comparisons remain nonzero on the closure -/
@[expose] public section
noncomputable section
namespace LeanK6.Structure.Shape
open LeanK6.Rigidity LeanK6.IntegralTensors.Orbit LeanK6.Closure Matrix

variable {S k : Type} [Fintype S] [Field k] (D : Shape S) (F : Rules S)

abbrev EmptyIndex := WordIndex F.n []

def emptyIndex : EmptyIndex F := fun i => Fin.elim0 i

def up (x : D.Entry F → k) (m : Mark S) :
    Matrix (WordIndex F.n [D.label m]) (EmptyIndex F) k :=
  layer F.n D.src D.tgt x (.marked m false)

def down (x : D.Entry F → k) (m : Mark S) :
    Matrix (EmptyIndex F) (WordIndex F.n [D.label m]) k :=
  layer F.n D.src D.tgt x (.marked m true)

def bubble (x : D.Entry F → k) (m : Mark S) : k :=
  (D.down F x m * D.up F x m) (emptyIndex F) (emptyIndex F)

theorem emptyAction (g : GaugeIndex F.n → k) (b : Bool) :
    wordAction F.n [] (fun i => matrixAt F.n g i b) = 1 := by
  rw [← wordAction_one F.n []]
  ext i j
  simp [wordAction]

theorem up_move (x : D.Entry F → k) (m : Mark S) (g : GaugeIndex F.n → k) :
    D.up F (transformed F.n D.src D.tgt x g) m =
      wordAction F.n [D.label m] (fun i => matrixAt F.n g i true) * D.up F x m := by
  unfold up
  rw [transformed_layer]
  simp only [src,tgt,emptyAction]
  exact Matrix.mul_one _

theorem down_move (x : D.Entry F → k) (m : Mark S) (g : GaugeIndex F.n → k) :
    D.down F (transformed F.n D.src D.tgt x g) m =
      D.down F x m * wordAction F.n [D.label m] (fun i => matrixAt F.n g i false) := by
  unfold down
  rw [transformed_layer]
  simp only [src,tgt,emptyAction]
  exact congrArg (fun A => A * wordAction F.n [D.label m] (fun i => matrixAt F.n g i false))
    (Matrix.one_mul (D.down F x m))

theorem bubble_move (x : D.Entry F → k) (m : Mark S)
    (g : GaugeIndex F.n → k) (hg : IsGauge F.n g) :
    D.bubble F (transformed F.n D.src D.tgt x g) m = D.bubble F x m := by
  have he : (fun i => matrixAt F.n g i false * matrixAt F.n g i true) = fun _ => 1 :=
    funext fun i => hg i false
  rw [bubble,bubble,up_move,down_move,Matrix.mul_assoc,← Matrix.mul_assoc (wordAction _ _ _),
    ← wordAction_mul,he,wordAction_one,Matrix.one_mul]

theorem bubble_polynomial (m : Mark S) : Regular (k := k) fun x => D.bubble F x m := by
  have hd : RegularMat (k := k) fun x => D.down F x m := fun _ _ => reg_entry _
  have hu : RegularMat (k := k) fun x => D.up F x m := fun _ _ => reg_entry _
  exact hd.mul hu _ _

theorem mark_survives (x y : D.Entry F → k) (h : OnClosure F.n D.src D.tgt x y)
    (m : Mark S) (hm : D.bubble F x m ≠ 0) :
    layer F.n D.src D.tgt y (.marked m false) ≠ 0 := by
  have he : D.bubble F y m = D.bubble F x m :=
    h.identity (D.bubble_polynomial F m) (D.bubble_move F x m)
  intro hzero
  change D.up F y m = 0 at hzero
  exact hm (he.symm.trans (by rw [bubble,hzero,Matrix.mul_zero,Matrix.zero_apply]))

end LeanK6.Structure.Shape
