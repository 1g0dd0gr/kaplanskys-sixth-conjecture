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

public import LeanK6.Divisibility.TensorProducts.Columns
public import LeanK6.Divisibility.TensorProducts.Pairs
public import LeanK6.Divisibility.TensorProducts.CoverDual

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace LeanK6.TraceBounds.External
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double Module
open LeanK6.Ultra LeanK6.Orthogonal
open scoped TensorProduct Kronecker
set_option maxHeartbeats 600000
set_option maxRecDepth 5500
variable {p : ℕ} [Fact p.Prime] {H ι : Type} [Fintype ι] [DecidableEq ι] {t : Table ι}
  [Ring H] [HopfAlgebra (Local p) H] {b : Basis ι (Local p) H} {hb : Fits b t}
  {hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))}
  {HE : Type} [Ring HE] [HopfAlgebra (Local p) HE]
  (be : Basis (ι × ι) (Local p) HE) (hbe : Fits be (times t t))
  {he : read be = grid (read b) (cop (read b))}


namespace Cover
variable {U V W Z : Letter.{0} (times t t) (read be)}
    (S : Cover hb hs he U) (T : Cover hb hs he V) (L : Cover hb hs he W) (P : Cover hb hs he Z)
    {N : ℕ} {Q : Central b hb N} (R : Q.Ribbon hs)

local notation "K" => Local p

open scoped Matrix
variable (hse : Function.Involutive (HopfAlgebra.antipode (Local p) (A:=HE)))

theorem left_split (i : S.I) : S.right i * S.left i = 1 := S.split i
theorem left_off (i j : S.I) (h : i ≠ j) : S.right i * S.left j = 0 := S.off i j h

include R in
theorem capLeft :
    ((S.dual hs hbe hse).tensor be hbe S).Allows Q (Cover.star be hbe hb hs he) 0
      (Duality.cap K U.V) := by
  rintro ⟨i,j⟩ ⟨⟩
  change Admits Q (((S.tile i).dual hs).join (S.tile j)) (Tile.star b hb) 0
    (perm K unitPair.symm * Duality.cap K U.V * (((S.right i)ᵀ ⊗ₖ S.left j) *
      perm K (turn (S.tile i).L.V (S.tile i).R.V (S.tile j).L.V (S.tile j).R.V).symm))
  rw [Matrix.mul_assoc,← Matrix.mul_assoc (Duality.cap _ _),capL]
  by_cases h : i = j
  · subst j
    rw [S.left_split be,pairing_one,← Matrix.mul_assoc, turnCap]
    exact Admits.good (X:=((S.tile i).dual hs).join (S.tile i)) (Y:=Tile.star b hb)
      (R.capLeft (S.tile i).l) (R.cap (S.tile i).r)
  · rw [S.left_off be i j h,pairing_zero,Matrix.zero_mul,Matrix.mul_zero]
    exact Admits.zero

include R in
theorem cap :
    (S.tensor be hbe (S.dual hs hbe hse)).Allows Q (Cover.star be hbe hb hs he) 0
      (Duality.cap K U.V) := by
  rintro ⟨i,j⟩ ⟨⟩
  change Admits Q ((S.tile i).join ((S.tile j).dual hs)) (Tile.star b hb) 0
    (perm K unitPair.symm * Duality.cap K U.V * ((S.left i ⊗ₖ (S.right j)ᵀ) *
      perm K (turn (S.tile i).L.V (S.tile i).R.V (S.tile j).L.V (S.tile j).R.V).symm))
  rw [Matrix.mul_assoc,← Matrix.mul_assoc (Duality.cap _ _),capR]
  by_cases h : i = j
  · subst j
    rw [S.left_split be,Matrix.transpose_one,pairing_one,← Matrix.mul_assoc,turnCap]
    exact Admits.good (X:=(S.tile i).join ((S.tile i).dual hs)) (Y:=Tile.star b hb)
      (R.cap (S.tile i).l) (R.capLeft (S.tile i).r)
  · rw [S.left_off be j i (Ne.symm h),Matrix.transpose_zero,pairing_zero,Matrix.zero_mul,Matrix.mul_zero]
    exact Admits.zero

end Cover
end LeanK6.TraceBounds.External
