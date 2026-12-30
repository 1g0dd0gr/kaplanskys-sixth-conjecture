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

public import LeanK6.TensorNorms.Filtrations.Dual
public import LeanK6.Algebra.Antipode.Action

@[expose] public section

/-! # Re-reading the table and identifying the dual-tensor action -/
noncomputable section
namespace LeanK6.Power.Half
open Module LeanK6.GroundField

variable {K H ι : Type*} [Field K] [Ring H] [Fintype ι] {t : Table ι}
variable [Algebra K H] [DecidableEq ι] (b : Basis ι K H)
    (hb : Fits b t) (x : Slot ι → K) (hx : Valid t x)

theorem read_rebuild :
    let _ := hopfOfTable b t x hb hx
    read b = x :=
  coordinates_hopfOfTable b t x hb hx

end LeanK6.Power.Half

namespace LeanK6.TraceBounds.Center

open Module LeanK6.GroundField LeanK6.LocalBridge LeanK6.Power.Half Matrix
open scoped Kronecker TensorProduct

variable {K H : Type*} [Field K] [Ring H] [HopfAlgebra K H]
local notation "S" => HopfAlgebra.antipode K (A := H)

section GeneratingWord
variable {n : ℕ} {d m : Fin n → ℕ} (c : Basis (BlockIx d) K H)
    (hb : Fits c (matrixTable d))

def word (hb : Fits c (matrixTable d)) (m : Fin n → ℕ) :=
  (dual c hb (actionOnBlocks K d m)).tensor (read_valid c hb) (actionOnBlocks K d m)

include hb in
theorem word_eq (m : Fin n → ℕ) : (word c hb m).mat = uAction m (read c) := by
  funext h
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [word, Action.tensor,combine_apply,dual_entry,actionOnBlocks,uAction,first,second,
    Matrix.sum_apply,Matrix.kronecker_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun g _ => ?_
  ring

include hb in
theorem word_compatible (hS : Function.Involutive S)
    {R : Action (matrixTable d) K (Coord d m)} (hR : R.mat = rho K m)
    {A : Coaction (read c) (Coord d m)} (h : CompatibleActionCoaction R A) :
    CompatibleActionCoaction (word c hb m) ((dualCo c A).tensor (read_valid c hb) A) := by
  have he : R = actionOnBlocks K d m := by cases R; congr
  subst R
  exact CompatibleActionCoaction.tensor c hb (read_valid c hb) (dual_compatible c hb hS h) h

end GeneratingWord

end LeanK6.TraceBounds.Center
