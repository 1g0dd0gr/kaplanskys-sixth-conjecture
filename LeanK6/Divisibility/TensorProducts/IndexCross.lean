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

public import LeanK6.Divisibility.TensorProducts.IndexOps
public import LeanK6.TensorNorms.Filtrations.Action

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace LeanK6.Power.Half.Double.Index
open LeanK6.GroundField Module

variable {ι κ K H : Type} [Field K] [Ring H] [HopfAlgebra K H]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {t : Table ι} {t' : Table κ} {b : Basis ι K H}
  (hb : Fits b t) (e : ι ≃ κ) (hb' : Fits (b.reindex e) t')
  {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

omit [DecidableEq ι] [DecidableEq κ] in
theorem rev_index (B : Action t K W) (s : ι → ι → K) (g : κ) :
    rev (action hb e hb' B) (fun i j => s (e.symm i) (e.symm j)) g =
      rev B s (e.symm g) := by
  exact sum_index e (fun j => s (e.symm g) j • B.mat j)

omit [DecidableEq ι] [DecidableEq κ] in
theorem inverse_cross_index (A : Coaction (read b) V) (B : Action t K W) (s : ι → ι → K) :
    inverseCross (coaction e A) (action hb e hb' B) (fun i j => s (e.symm i) (e.symm j)) =
      inverseCross A B s := by
  unfold inverseCross
  simp_rw [rev_index hb e hb']
  exact sum_index e (fun j => swapped (rev B s j) (A.mat j))

omit [DecidableEq ι] [DecidableEq κ] in
theorem inverse_cross_antipode_index (A : Coaction (read b) V) (B : Action t K W) :
    inverseCross (coaction e A) (action hb e hb' B) (antipode (read (b.reindex e))) =
      inverseCross A B (antipode (read b)) := by
  rw [show antipode (read (b.reindex e)) = (fun i j => antipode (read b) (e.symm i) (e.symm j)) from funext (fun i => funext (anti_index e i))]
  exact inverse_cross_index hb e hb' A B _


end LeanK6.Power.Half.Double.Index
