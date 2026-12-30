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

public import LeanK6.TensorNorms.Filtrations.Form

@[expose] public section

/-! # Inclusion and projection of the summands of a word -/

noncomputable section
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 6000
namespace LeanK6.Flag.TensorSlots

attribute [local implicit_reducible] State.sumWord

namespace Site
open Matrix LeanK6.GroundField LeanK6.Power.Half
open scoped Kronecker
variable {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι] {t : Table ι}
    {x : LeanK6.GroundField.Slot ι → K}
    {n : ℕ} (U : Fin n → Double.Letter.{0} t x)

theorem cell_same (i : Fin n) : Double.removeCell U i * Double.insertCell U i = 1 := by
  ext a b
  simp [Double.removeCell,Double.insertCell,Matrix.mul_apply,Matrix.one_apply,
    Function.swap,eq_comm]

theorem cell_diff (i k : Fin n) (h : k ≠ i) :
    Double.removeCell U i * Double.insertCell U k = 0 := by
  ext a b
  simp [Double.removeCell,Double.insertCell,Matrix.mul_apply,Function.swap,h,h.symm]

theorem cell_inj (i : Fin n) : Function.Injective (Double.insertCell U i).mulVecLin := by
  have e : (Double.removeCell U i).mulVecLin.comp (Double.insertCell U i).mulVecLin = LinearMap.id := by
    rw [← Matrix.mulVecLin_mul,cell_same,Matrix.mulVecLin_one]
  exact Function.LeftInverse.injective (g := (Double.removeCell U i).mulVecLin)
    fun z => LinearMap.congr_fun e z

end Site
end LeanK6.Flag.TensorSlots
