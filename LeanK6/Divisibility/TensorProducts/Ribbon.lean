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

public import LeanK6.Divisibility.TensorProducts.Joint
public import LeanK6.Divisibility.TensorProducts.Assoc
public import LeanK6.Divisibility.TensorProducts.Unitor
public import LeanK6.Divisibility.TensorProducts.Braid
public import LeanK6.Divisibility.TensorProducts.Reverse
public import LeanK6.Divisibility.TensorProducts.Cup
public import LeanK6.Divisibility.TensorProducts.CoverPivot

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Positivity of all structural arrows for the external central norm. -/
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


variable {N : ℕ} (Q : Central b hb N)
  {n : ℕ} {d : Fin n → ℕ} {z : Slot (BlockIx d) → Local p}
  {G : Generators t (read b) (matrixTable d)}
  (γ : Block.Realizes.{0} G z)
  {r : ℕ} {m : Fin r → ℕ} {w : Slot (BlockIx m) → Local p}
  {GE : Generators (times t t) (read be) (matrixTable m)}
  (Γ : Block.Realizes.{0} GE w)
  (A : ∀ U : Letter.{0} (times t t) (read be), Cover hb hs he U)

namespace Cover
variable {U V W Z : Letter.{0} (times t t) (read be)}

variable (hse : Function.Involutive (HopfAlgebra.antipode (Local p) (A:=HE)))
  (R : Q.Ribbon hs)

include R in
theorem joint_ribbon (move : Tile.BraidRule (hb:=hb) be hs he := Tile.over_move be) :
    (joint be hbe Q γ Γ A).Ribbon hse where
  ident u := by rw [support]; exact identity be (assign be hbe A u) R
  inc u i := by
    rw [support,assign]
    exact allows_insert Q R (fun j => assign be hbe A (u j)) i
  proj u i := by
    rw [support,assign]
    exact allows_remove Q R (fun j => assign be hbe A (u j)) i
  assoc u v w := by
    simp only [support,assign]
    exact associator be hbe (assign be hbe A u) (assign be hbe A v) (assign be hbe A w) R
  lunit u := by
    simp only [support,assign]
    exact leftUnitor be hbe (assign be hbe A u) R
  runit u := by
    simp only [support,assign]
    exact rightUnitor be hbe (assign be hbe A u) R
  dunit := by
    simp only [support,assign]
    exact dunit be hbe R hse
  reverse u v := by
    simp only [support,assign]
    exact reverse be hbe (assign be hbe A u) (assign be hbe A v) R hse
  pivot u := by
    simp only [support,assign]
    exact allows_pivot hs hbe hse Q R (assign be hbe A u)
  braid u v := by
    simp only [support,assign]
    exact braid be hbe (assign be hbe A u) (assign be hbe A v) R move
  unbraid u v := by
    simp only [support,assign]
    exact unbraid be hbe (assign be hbe A u) (assign be hbe A v) R hse move
  cup u := by
    simp only [support,assign]
    exact cup be hbe (assign be hbe A u) R hse
  cupLeft u := by
    simp only [support,assign]
    exact cupLeft be hbe (assign be hbe A u) R hse
  capLeft u := by
    simp only [support,assign]
    exact capLeft be hbe (assign be hbe A u) R hse
  cap u := by
    simp only [support,assign]
    exact cap be hbe (assign be hbe A u) R hse


end Cover
end LeanK6.TraceBounds.External
