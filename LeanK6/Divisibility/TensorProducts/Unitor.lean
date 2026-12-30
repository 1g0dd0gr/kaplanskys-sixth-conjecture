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

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace LeanK6.TraceBounds.External
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double Module
open LeanK6.Ultra LeanK6.Orthogonal
open scoped TensorProduct Kronecker
set_option maxHeartbeats 420000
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
theorem leftUnitor :
    ((Cover.star be hbe hb hs he).tensor be hbe S).Allows Q S 0
      (perm K (Equiv.punitProd U.V)) ∧
    S.Allows Q ((Cover.star be hbe hb hs he).tensor be hbe S) 0
      (perm K (Equiv.punitProd U.V).symm) := by
  constructor
  · refine via_perm be ((Cover.star be hbe hb hs he).tensor be hbe S) S (Q:=Q) (Equiv.punitProd U.V) (fun i => i.2)
      (fun i => Equiv.punitProd (S.tile i.2).L.V)
      (fun i => Equiv.prodPUnit (S.tile i.2).R.V)
      (fun i => (R.lunit (S.tile i.2).l).1)
      (fun i => (R.runit (S.tile i.2).r).1) ?_
    rintro ⟨⟨⟩,i⟩ x ⟨⟨_,a⟩,c,_⟩
    rw [left_tensor,left_star,one_mul]
    rfl
  · refine via_perm be S ((Cover.star be hbe hb hs he).tensor be hbe S) (Q:=Q) (Equiv.punitProd U.V).symm (fun i => ((),i))
      (fun i => (Equiv.punitProd (S.tile i).L.V).symm)
      (fun i => (Equiv.prodPUnit (S.tile i).R.V).symm)
      (fun i => (R.lunit (S.tile i).l).2)
      (fun i => (R.runit (S.tile i).r).2) ?_
    rintro i ⟨⟨⟩,x⟩ a
    rw [left_tensor,left_star,one_mul]
    rfl

include R in
theorem rightUnitor :
    (S.tensor be hbe (Cover.star be hbe hb hs he)).Allows Q S 0
      (perm K (Equiv.prodPUnit U.V)) ∧
    S.Allows Q (S.tensor be hbe (Cover.star be hbe hb hs he)) 0
      (perm K (Equiv.prodPUnit U.V).symm) := by
  constructor
  · refine via_perm be (S.tensor be hbe (Cover.star be hbe hb hs he)) S (Q:=Q) (Equiv.prodPUnit U.V) (fun i => i.1)
      (fun i => Equiv.prodPUnit (S.tile i.1).L.V)
      (fun i => Equiv.punitProd (S.tile i.1).R.V)
      (fun i => (R.runit (S.tile i.1).l).1)
      (fun i => (R.lunit (S.tile i.1).r).1) ?_
    rintro ⟨i,⟨⟩⟩ x ⟨⟨a,_⟩,_,c⟩
    rw [left_tensor,left_star,mul_one]
    rfl
  · refine via_perm be S (S.tensor be hbe (Cover.star be hbe hb hs he)) (Q:=Q) (Equiv.prodPUnit U.V).symm (fun i => (i,()))
      (fun i => (Equiv.prodPUnit (S.tile i).L.V).symm)
      (fun i => (Equiv.punitProd (S.tile i).R.V).symm)
      (fun i => (R.runit (S.tile i).l).2)
      (fun i => (R.lunit (S.tile i).r).2) ?_
    rintro i ⟨x,⟨⟩⟩ a
    rw [left_tensor,left_star,mul_one]
    rfl

end Cover
end LeanK6.TraceBounds.External
