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

public import LeanK6.Algebra.TracePairing
public import LeanK6.Algebra.Antipode.TraceDualSum
public import LeanK6.Divisibility.DiagonalObject.SurfaceGeneralNative

public section

/-!
# The diagonal trace on simple objects
-/

noncomputable section
namespace LeanK6.TraceBounds

open Module Matrix HopfAlgebra LeanK6.GroundField LeanK6.LocalBridge LeanK6.TracePairing
open scoped Kronecker

variable {K : Type} [Field K] [CharZero K] {n : ℕ} {d m : Fin n → ℕ}

/-- For the table and tensor operator of `Diagonal.table_trace_via_beta`, uniqueness
follows by restriction to the simple pairs in the direct sum. -/
theorem table_trace_via_simple_beta (hd : ∀ i, NeZero (d i))
    (y : Slot (BlockIx d) → K) (hy : Valid (matrixTable d) y)
    (f g : Blocks (SimpleCoord m) K) :
    Matrix.trace (((amplify (SimpleCoord d) f) ⊗ₖ (amplify (SimpleCoord d) g)) *
        bent (diagonal m y)) =
      (Fintype.card (BlockIx d) : K) *
        Matrix.trace ((amplify (SimpleCoord d) f) * (amplify (SimpleCoord d) g)) := by
  let e : SplitAlg K d ≃ₐ[K] SplitAlg K d := AlgEquiv.refl
  let b := splitBasis e
  let : ∀ i, NeZero (d i) := hd
  have hfit : Fits b (matrixTable d) := split_fits e
  let := hopfOfTable b (matrixTable d) y hfit hy
  have hb : Diagonal.table b = y := coordinates_hopfOfTable b (matrixTable d) y hfit hy
  have hsi := AntipodeTrace.involutive_table_charZero hd y hy
  rw [← hb] at hsi
  have hs := Diagonal.involutive_of_table b hsi
  have hβ : Diagonal.BetaExt K (SplitAlg K d) := by
    intro G L hG hL he
    exact Plank.SurfaceSummands.native_B_ext_via_general b hfit hs hG hL he
  rw [← hb]
  exact Diagonal.amplified_trace_of_beta_ext hβ b hfit hs f g

end LeanK6.TraceBounds
