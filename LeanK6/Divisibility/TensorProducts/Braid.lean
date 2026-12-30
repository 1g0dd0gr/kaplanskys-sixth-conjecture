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

public import LeanK6.Divisibility.TensorProducts.Move

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace LeanK6.TraceBounds.External
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double Module
open LeanK6.Ultra LeanK6.Orthogonal
open scoped TensorProduct Kronecker
set_option maxHeartbeats 1100000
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

include R in
theorem braid (move : Tile.BraidRule (hb:=hb) be hs he := Tile.over_move be) :
    (S.tensor be hbe T).Allows Q (T.tensor be hbe S) 0 (cross U.A V.R) := by
  refine via_inc be (S.tensor be hbe T) (T.tensor be hbe S) (Q:=Q)
    (fun i => (i.2,i.1)) (fun i => Tile.over (S.tile i.1) (T.tile i.2)) ?_ ?_
  · rintro ⟨i,j⟩
    exact Admits.good (X:=(S.tile i).join (T.tile j)) (Y:=(T.tile j).join (S.tile i))
      (R.braid (S.tile i).l (T.tile j).l) (R.unbraid (S.tile i).r (T.tile j).r)
  · rintro ⟨i,j⟩
    change cross U.A V.R * ((S.inc i ⊗ₖ T.inc j) * perm K (Tile.axis hs he (S.tile i) (T.tile j)).symm) =
      ((T.inc j ⊗ₖ S.inc i) * perm K (Tile.axis hs he (T.tile j) (S.tile i)).symm) *
        Tile.overM be hs he (S.tile i) (T.tile j)
    rw [← Matrix.mul_assoc,← natural_two (A:=(S.Port i).A) (A':=U.A) (R:=(T.Port j).R)
      (R':=V.R) _ _ (S.inc_mem i).2 (T.inc_mem j).1,
      Matrix.mul_assoc,move,← Matrix.mul_assoc]

include R in
theorem unbraid (hse : Function.Involutive (HopfAlgebra.antipode K (A:=HE)))
    (move : Tile.BraidRule (hb:=hb) be hs he := Tile.over_move be) :
    (T.tensor be hbe S).Allows Q (S.tensor be hbe T) 0
      (inverseCross U.A V.R (antipode (read be))) := by
  refine via_inc be (T.tensor be hbe S) (S.tensor be hbe T) (Q:=Q)
    (fun i => (i.2,i.1)) (fun i => Tile.under (S.tile i.2) (T.tile i.1)) ?_ ?_
  · rintro ⟨j,i⟩
    exact Admits.good (X:=(T.tile j).join (S.tile i)) (Y:=(S.tile i).join (T.tile j))
      (R.unbraid (S.tile i).l (T.tile j).l) (R.braid (S.tile i).r (T.tile j).r)
  · rintro ⟨j,i⟩
    change inverseCross U.A V.R (antipode (read be)) *
      ((T.inc j ⊗ₖ S.inc i) * perm K (Tile.axis hs he (T.tile j) (S.tile i)).symm) =
      ((S.inc i ⊗ₖ T.inc j) * perm K (Tile.axis hs he (S.tile i) (T.tile j)).symm) *
        Tile.underM be hs he (S.tile i) (T.tile j)
    rw [← Matrix.mul_assoc,← inverse_natural (A:=(S.Port i).A) (A':=U.A) (R:=(T.Port j).R)
      (R':=V.R) (read_reverse be hbe hse) _ _ (S.inc_mem i).2 (T.inc_mem j).1,
      Matrix.mul_assoc,Tile.under_move be hbe hse _ _ move,← Matrix.mul_assoc]

end Cover
end LeanK6.TraceBounds.External
