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

public import LeanK6.Divisibility.ProductActions.ExteriorCrop

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace LeanK6.TraceBounds.Stage
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double Module
open LeanK6.TraceBounds.External LeanK6.Ultra
open scoped Kronecker
set_option maxHeartbeats 750000
set_option maxRecDepth 5500

/-- Identify `P* P Q Q*` with `X_U` for `U = V* V`.  In the left factor
the dual of a product reverses the coordinates.  In the right factor
the tensor product of the reversed category has this effect. -/
def bendPack (V : Type) :
    (((V × Unit) × (V × Unit)) × ((Unit × V) × (Unit × V))) ≃ ((V × V) × (V × V)) where
  toFun x := ((x.1.2.1,x.1.1.1),(x.2.2.2,x.2.1.2))
  invFun y := (((y.1.2,()),(y.1.1,())),(((),y.2.2),((),y.2.1)))
  left_inv := by rintro ⟨⟨⟨a,⟨⟩⟩,⟨b,⟨⟩⟩⟩,⟨⟨⟨⟩,c⟩,⟨⟨⟩,d⟩⟩⟩; rfl
  right_inv _ := rfl

variable {p : ℕ} [Fact p.Prime] {H ι : Type} [Fintype ι] [DecidableEq ι] {t : Table ι}
  [Ring H] [HopfAlgebra (Local p) H] {b : Basis ι (Local p) H} {hb : Fits b t}
  (hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H)))
  {HE : Type} [Ring HE] [HopfAlgebra (Local p) HE]
  {be : Basis (ι × ι) (Local p) HE} (hbe : Fits be (times t t))
  (hse : Function.Involutive (HopfAlgebra.antipode (Local p) (A := HE)))
  (he : read be = grid (read b) (cop (read b)))
  (Y : Tag b hb)
  {N : ℕ} {Q : Central b hb N} (R : Q.Ribbon hs)

local notation "K" => Local p

namespace Cover

theorem singleton_inc (A : Tile b hb) (i j : A.V) :
    (Cover.singleton hs he A).left () i j = if i = j then (1:K) else 0 :=
  Matrix.one_apply

theorem singleton_dual_inc (A : Tile b hb) (i j : A.V) :
    (Cover.dual hs hbe hse (Cover.singleton hs he A)).left () i j =
      if i = j then (1:K) else 0 := by
  change (1 : Matrix A.V A.V K) j i = _
  simp [Matrix.one_apply,eq_comm]

include R in
theorem normalized_input :
    (((Cover.singleton hs he (Tag.tileL Y)).dual hs hbe hse).tensor be hbe
      (Cover.singleton hs he (Tag.tileL Y))).tensor be hbe
        ((Cover.singleton hs he (Tag.tileR Y)).tensor be hbe
          ((Cover.singleton hs he (Tag.tileR Y)).dual hs hbe hse)) |>.Allows Q
      (Tile.flat be hs he ((Y.form.dual hs).tensor Y.form)) 0
      (perm K (bendPack Y.V)) := by
  intro ii jj
  rcases ii with ⟨⟨⟨⟩,⟨⟩⟩,⟨⟨⟩,⟨⟩⟩⟩
  rcases jj with ⟨⟩
  let A := Cover.singleton hs he (Tag.tileL Y)
  let B := Cover.singleton hs he (Tag.tileR Y)
  let S := ((A.dual hs hbe hse).tensor be hbe A).tensor be hbe
    (B.tensor be hbe (B.dual hs hbe hse))
  let j : S.I := (((),()),((),()))
  let T := Tile.flat be hs he ((Y.form.dual hs).tensor Y.form)
  have hb : Admits Q (S.tile j) (T.tile ()) 0
      (perm K (trimSwap Y.V) ⊗ₖ perm K (trim (Y.V × Y.V))) :=
    Admits.good (trim_swap_support R Y.form) (trim_support R ((Y.form.dual hs).tensor Y.form))
  let Jmat : Matrix (((Y.V × Unit) × (Y.V × Unit)) × ((Unit × Y.V) × (Unit × Y.V)))
      (((Y.V × Y.V) × (Unit × Unit)) × ((Y.V × Y.V) × (Unit × Unit))) K := S.inc j
  have e : (perm K (bendPack Y.V) * Jmat) =
      perm K (trimSwap Y.V) ⊗ₖ perm K (trim (Y.V × Y.V)) := by
    ext ⟨⟨a,b⟩,⟨c,d⟩⟩ ⟨⟨⟨i,j'⟩,⟨⟨⟩,⟨⟩⟩⟩,⟨⟨k,l⟩,⟨⟨⟩,⟨⟩⟩⟩⟩
    rw [perm_mul_entry]
    change (External.Cover.tensor be hbe ((A.dual hs hbe hse).tensor be hbe A)
      (B.tensor be hbe (B.dual hs hbe hse))).left (((),()),((),()))
      ((bendPack Y.V).symm ((a,b),(c,d))) (((i,j'),((),())),((k,l),((),()))) = _
    rw [External.Cover.left_tensor,External.Cover.left_tensor,External.Cover.left_tensor]
    dsimp only [A,B]
    rw [singleton_dual_inc hs hbe hse he,singleton_inc hs he,singleton_inc hs he,
        singleton_dual_inc hs hbe hse he]
    simp [bendPack,trimSwap,trim,perm,unitPair,Prod.mk.injEq,
      ite_and, mul_ite, and_comm]
  change Admits Q (S.tile j) (T.tile ()) 0
    ((1 : Matrix ((Y.V × Y.V) × (Y.V × Y.V)) ((Y.V × Y.V) × (Y.V × Y.V)) K) *
      perm K (bendPack Y.V) * Jmat)
  rw [Matrix.one_mul,e]
  exact hb

end Cover

include R in
/-- Both exterior factors carry their specified presentation, also when
their underlying objects coincide. -/
theorem Tag.display_input (A : ∀ U : Letter.{0} (times t t) (read be), Cover hb hs he U) :
    (External.Cover.assign be hbe A
      ((Tag.outL hs he Y).bent hse (Tag.outR hs he Y)).form).Allows Q
      (Tile.flat be hs he ((Y.form.dual hs).tensor Y.form)) 0
      (perm K (bendPack Y.V)) := by
  have hL : External.Cover.assign be hbe A (Tag.outL hs he Y).form =
      External.Cover.singleton hs he (Tag.tileL Y) :=
    External.Cover.assign_display be hbe A _
  have hR : External.Cover.assign be hbe A (Tag.outR hs he Y).form =
      External.Cover.singleton hs he (Tag.tileR Y) :=
    External.Cover.assign_display be hbe A _
  simp only [Tag.bent,Tag.prod,Tag.contra,External.Cover.assign,hL,hR]
  exact Cover.normalized_input hs hbe hse he Y R

include R in
theorem Tag.input (default : ∀ U : Letter.{0} (times t t) (read be), Cover hb hs he U)
    (_ne : (Tag.outL (hbe:=hbe) hs he Y).obj ≠ (Tag.outR (hbe:=hbe) hs he Y).obj) :
    (External.Cover.assign be hbe (Tag.tiling (hbe:=hbe) hs he Y default)
      ((Tag.outL hs he Y).bent hse (Tag.outR hs he Y)).form).Allows Q
      (Tile.flat be hs he ((Y.form.dual hs).tensor Y.form)) 0
      (perm K (bendPack Y.V)) := by
  exact Tag.display_input hs hbe hse he Y R _


end LeanK6.TraceBounds.Stage
