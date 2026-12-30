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
public import LeanK6.LinkInvariants.Embeddings.Coordinates
public import LeanK6.LinkInvariants.Framing.Regular

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanK6.Divisibility.Spatial

open LeanK6.Divisibility.LinkApprox LeanK6.Divisibility.LinkPosition

variable {C : Type*} {n : ℕ}

open LeanK6.Divisibility.Framing

def plane (d : E3) : Fin 2 → ℝ := ![d 0,d 1]

theorem plane_ne_zero {d : E3} (h : Nonvertical d) : plane d ≠ 0 := by
  intro e
  exact (nonvertical_iff.mp h).elim (fun q => q (congrFun e 0)) (fun q => q (congrFun e 1))

theorem plane_independent {d e : E3} (h : detXY d e ≠ 0) :
    LinearIndependent ℝ ![plane d,plane e] := by
  apply (LinearIndependent.pair_iff' (plane_ne_zero (detXY_ne_nonvertical h))).mpr
  intro a eq
  have x : a * d 0 = e 0 := congrFun eq 0
  have y : a * d 1 = e 1 := congrFun eq 1
  apply h
  rw [detXY,← x,← y]
  ring

variable [NeZero n] {v : C → Fin n → E3}

theorem xyRegular.projected (r : xyRegular v) (hn : 3 ≤ n) (c : C) :
    ProjectedRegular (v c) := by
  intro k
  have s := cycle_noShort C hn
  have R : Regular (xCoord v) (yCoord v) := r
  have ne (i : Vertex C n) := sub_ne_zero.mpr (R.inj.ne (s.step i)).symm
  intro bad
  apply R.chain s (c,k)
  apply (div_eq_div_iff (ne (c,k)) (ne (cycle C n (c,k)))).mpr
  have h := sub_eq_zero.mp bad
  rw [mul_comm ((edgeVector (v c) k) 1)] at h
  exact h

theorem xyRegular.edge (r : xyRegular v) (hn : 3 ≤ n) (c : C) (k : Fin n) :
    Nonvertical (edgeVector (v c) k) := (r.projected hn c).edge k

theorem xyRegular.independent (r : xyRegular v) (hn : 3 ≤ n) (c : C) (k : Fin n) :
    LinearIndependent ℝ ![plane (edgeVector (v c) k),plane (edgeVector (v c) (k+1))] :=
  plane_independent (r.projected hn c k)

theorem xyRegular.direction (r : xyRegular v) (hn : 3 ≤ n) (c : C) :
    RegularDirection (roundedDirection (v c)) := (r.projected hn c).direction

end LeanK6.Divisibility.Spatial
end

