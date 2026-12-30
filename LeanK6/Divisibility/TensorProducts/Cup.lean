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

public import LeanK6.Divisibility.TensorProducts.Cap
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

include R in
theorem cup :
    (Cover.star be hbe hb hs he).Allows Q ((S.dual hs hbe hse).tensor be hbe S) 0
      (Duality.cup K U.V) := by
  rintro ⟨⟩ ⟨i,j⟩
  change Admits Q (Tile.star b hb) (((S.tile i).dual hs).join (S.tile j)) 0
    (perm K (turn (S.tile i).L.V (S.tile i).R.V (S.tile j).L.V (S.tile j).R.V) *
      ((S.left i)ᵀ ⊗ₖ S.right j) * Duality.cup K U.V * perm K unitPair)
  rw [Matrix.mul_assoc _ _ (Duality.cup _ _),cupL]
  by_cases h : i = j
  · subst j
    rw [S.left_split be, Matrix.transpose_one, pairing_one]
    change Admits Q (Tile.star b hb) (((S.tile i).dual hs).join (S.tile i)) 0
      (perm K (turn (S.tile i).L.V (S.tile i).R.V (S.tile i).L.V (S.tile i).R.V) *
        Duality.cup K ((S.tile i).L.V × (S.tile i).R.V) * perm K unitPair)
    rw [turnCup]
    exact Admits.good (X:=Tile.star b hb) (Y:=((S.tile i).dual hs).join (S.tile i))
      (R.cup (S.tile i).l) (R.cupLeft (S.tile i).r)
  · rw [S.left_off be j i (Ne.symm h),Matrix.transpose_zero,pairing_zero,Matrix.transpose_zero,
        Matrix.mul_zero,Matrix.zero_mul]
    exact Admits.zero

include R in
theorem cupLeft :
    (Cover.star be hbe hb hs he).Allows Q (S.tensor be hbe (S.dual hs hbe hse)) 0
      (Duality.cup K U.V) := by
  rintro ⟨⟩ ⟨i,j⟩
  change Admits Q (Tile.star b hb) ((S.tile i).join ((S.tile j).dual hs)) 0
    (perm K (turn (S.tile i).L.V (S.tile i).R.V (S.tile j).L.V (S.tile j).R.V) *
      (S.right i ⊗ₖ (S.left j)ᵀ) * Duality.cup K U.V * perm K unitPair)
  rw [Matrix.mul_assoc _ _ (Duality.cup _ _),cupR]
  by_cases h : i = j
  · subst j
    rw [S.left_split be,pairing_one]
    change Admits Q (Tile.star b hb) ((S.tile i).join ((S.tile i).dual hs)) 0
      (perm K (turn (S.tile i).L.V (S.tile i).R.V (S.tile i).L.V (S.tile i).R.V) *
        Duality.cup K ((S.tile i).L.V × (S.tile i).R.V) * perm K unitPair)
    rw [turnCup]
    exact Admits.good (X:=Tile.star b hb) (Y:=(S.tile i).join ((S.tile i).dual hs))
      (R.cupLeft (S.tile i).l) (R.cup (S.tile i).r)
  · rw [S.left_off be i j h,pairing_zero,Matrix.transpose_zero,Matrix.mul_zero,Matrix.zero_mul]
    exact Admits.zero

end Cover
end LeanK6.TraceBounds.External
