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
set_option maxHeartbeats 610000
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
theorem associator :
    ((S.tensor be hbe T).tensor be hbe L).Allows Q (S.tensor be hbe (T.tensor be hbe L)) 0
        (perm K (Equiv.prodAssoc U.V V.V W.V)) ∧
    (S.tensor be hbe (T.tensor be hbe L)).Allows Q ((S.tensor be hbe T).tensor be hbe L) 0
        (perm K (Equiv.prodAssoc U.V V.V W.V).symm) := by
  constructor
  · refine via_perm be ((S.tensor be hbe T).tensor be hbe L) (S.tensor be hbe (T.tensor be hbe L)) (Q:=Q) (Equiv.prodAssoc U.V V.V W.V)
      (fun i => (i.1.1,(i.1.2,i.2)))
      (fun i => Equiv.prodAssoc (S.tile i.1.1).L.V (T.tile i.1.2).L.V (L.tile i.2).L.V)
      (fun i => (Equiv.prodAssoc (L.tile i.2).R.V (T.tile i.1.2).R.V (S.tile i.1.1).R.V).symm)
      (fun i => (R.assoc (S.tile i.1.1).l (T.tile i.1.2).l (L.tile i.2).l).1)
      (fun i => (R.assoc (L.tile i.2).r (T.tile i.1.2).r (S.tile i.1.1).r).2) ?_
    rintro ⟨⟨i,j⟩,k⟩ ⟨x,y,z⟩ ⟨⟨⟨a,b'⟩,c⟩,d,e,f⟩
    simp only [left_tensor]
    exact mul_assoc _ _ _
  · refine via_perm be (S.tensor be hbe (T.tensor be hbe L)) ((S.tensor be hbe T).tensor be hbe L) (Q:=Q) (Equiv.prodAssoc U.V V.V W.V).symm
      (fun i => ((i.1,i.2.1),i.2.2))
      (fun i => (Equiv.prodAssoc (S.tile i.1).L.V (T.tile i.2.1).L.V (L.tile i.2.2).L.V).symm)
      (fun i => Equiv.prodAssoc (L.tile i.2.2).R.V (T.tile i.2.1).R.V (S.tile i.1).R.V)
      (fun i => (R.assoc (S.tile i.1).l (T.tile i.2.1).l (L.tile i.2.2).l).2)
      (fun i => (R.assoc (L.tile i.2.2).r (T.tile i.2.1).r (S.tile i.1).r).1) ?_
    rintro ⟨i,j,k⟩ ⟨⟨x,y⟩,z⟩ ⟨⟨a,b',c⟩,⟨d,e⟩,f⟩
    simp only [left_tensor]
    exact (mul_assoc _ _ _).symm

end Cover
end LeanK6.TraceBounds.External
