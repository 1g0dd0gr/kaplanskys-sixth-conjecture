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

public import LeanK6.Divisibility.TensorProducts.Lower

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# The bound for merging two diagonal inputs
-/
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



variable {N : ℕ} {Q : Central b hb N} (R : Q.Ribbon hs)
  (hse : Function.Involutive (HopfAlgebra.antipode (Local p) (A:=HE)))
  {U V W Z : Letter.{0} (times t t) (read be)}
  {S : Cover hb hs he U} {T : Cover hb hs he V}
  {L : Cover hb hs he W} {P : Cover hb hs he Z}
  {r s : WithTop ℝ}

local notation "K" => Local p

namespace Tile

variable {X Y : Letter.{0} t (read b)}
    (u : Form b hb X) (v : Form b hb Y)

def pad (hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A:=H))) (u : Form b hb X) :
    Tile b hb := ⟨_,_,u.dual hs,u⟩

def pack (I J : Type) : ((I × I) × (J × J)) ≃ ((J × I) × (J × I)) where
  toFun x := ((x.2.1,x.1.1),(x.2.2,x.1.2))
  invFun y := ((y.1.2,y.2.2),(y.1.1,y.2.1))
  left_inv _ := rfl
  right_inv _ := rfl

variable (hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A:=H)))
    (he : read be = grid (read b) (cop (read b)))

def flat (u : Form b hb X) : Cover hb hs he ((pad hs u).out hs he) := Cover.singleton hs he _

theorem plain (x y : X.V × X.V) :
    (flat be hs he u).left () x y = if x = y then 1 else 0 :=
  by change (1 : Matrix _ _ (Local p)) x y = _; exact Matrix.one_apply


end Tile
end LeanK6.TraceBounds.External
