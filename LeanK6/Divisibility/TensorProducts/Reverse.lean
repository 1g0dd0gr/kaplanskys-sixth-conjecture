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

theorem left_dual (i : S.I) (x : U.V) (a : (S.tile i).V) :
    (S.dual hs hbe hse).left i x a = S.right i a x := rfl

include R in
theorem dunit :
    ((Cover.star be hbe hb hs he).dual hs hbe hse).Allows Q
      (Cover.star be hbe hb hs he) 0 (1 : Matrix Unit Unit K) ∧
    (Cover.star be hbe hb hs he).Allows Q ((Cover.star be hbe hb hs he).dual hs hbe hse)
      0 (1 : Matrix Unit Unit K) := by
  constructor
  · rintro ⟨⟩ ⟨⟩
    change Admits Q ((Tile.star b hb).dual hs) (Tile.star b hb) 0
      (perm K unitPair.symm * (1 : Matrix Unit Unit K) * (perm K unitPair.symm)ᵀ)
    rw [Matrix.mul_one,transpose_perm,Equiv.symm_symm,perm_inverse]
    have h := Admits.good (X:=(Tile.star b hb).dual hs) (Y:=Tile.star b hb) R.dunit.1 R.dunit.1
    rw [Matrix.one_kronecker_one] at h
    exact h
  · rintro ⟨⟩ ⟨⟩
    change Admits Q (Tile.star b hb) ((Tile.star b hb).dual hs) 0
      ((perm K unitPair)ᵀ * (1 : Matrix Unit Unit K) * perm K unitPair)
    rw [Matrix.mul_one,transpose_perm,perm_inverse]
    have h := Admits.good (X:=Tile.star b hb) (Y:=(Tile.star b hb).dual hs) R.dunit.2 R.dunit.2
    rw [Matrix.one_kronecker_one] at h
    exact h

include R in
theorem reverse :
    ((S.tensor be hbe T).dual hs hbe hse).Allows Q
      ((T.dual hs hbe hse).tensor be hbe (S.dual hs hbe hse)) 0
      (perm K (Equiv.prodComm U.V V.V)) ∧
    ((T.dual hs hbe hse).tensor be hbe (S.dual hs hbe hse)).Allows Q
      ((S.tensor be hbe T).dual hs hbe hse) 0
      (perm K (Equiv.prodComm U.V V.V).symm) := by
  constructor
  · refine via_perm be ((S.tensor be hbe T).dual hs hbe hse)
      ((T.dual hs hbe hse).tensor be hbe (S.dual hs hbe hse)) (Q:=Q)
      (Equiv.prodComm U.V V.V) (fun i => (i.2,i.1))
      (fun i => Equiv.prodComm (S.tile i.1).L.V (T.tile i.2).L.V)
      (fun i => Equiv.prodComm (T.tile i.2).R.V (S.tile i.1).R.V)
      (fun i => (R.reverse (S.tile i.1).l (T.tile i.2).l).1)
      (fun i => (R.reverse (T.tile i.2).r (S.tile i.1).r).1) ?_
    rintro ⟨i,j⟩ ⟨x,y⟩ ⟨⟨a,b'⟩,c,d⟩
    simp only [left_dual,left_tensor,right_tensor]
    exact mul_comm _ _
  · refine via_perm be ((T.dual hs hbe hse).tensor be hbe (S.dual hs hbe hse))
      ((S.tensor be hbe T).dual hs hbe hse) (Q:=Q)
      (Equiv.prodComm U.V V.V).symm (fun i => (i.2,i.1))
      (fun i => (Equiv.prodComm (S.tile i.2).L.V (T.tile i.1).L.V).symm)
      (fun i => (Equiv.prodComm (T.tile i.1).R.V (S.tile i.2).R.V).symm)
      (fun i => (R.reverse (S.tile i.2).l (T.tile i.1).l).2)
      (fun i => (R.reverse (T.tile i.1).r (S.tile i.2).r).2) ?_
    rintro ⟨j,i⟩ ⟨x,y⟩ ⟨⟨a,b'⟩,c,d⟩
    simp only [left_dual,left_tensor,right_tensor]
    exact mul_comm _ _

end Cover
end LeanK6.TraceBounds.External
