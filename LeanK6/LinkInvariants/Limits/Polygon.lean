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

public import LeanK6.LinkInvariants.Limits.Rounding

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.LinkLimit
open Slabs Refinement LinkApprox Framing Spatial LeanK6.Statements.Links
open Set Filter Topology Function
open scoped Classical
variable {I J C E : Type*} {l : Filter I} {k : Filter J} {a b c d x t u r s : ℝ}
    {n m : ℕ} [NeZero n] [NeZero m] {D : Type}


open Regularization
variable [Finite C] {p : MeshState C n} {col : C → D} {d : FramedLink D}

theorem polygon_reads (a : Admissible p) (h : Reads p col d) :
    Calculates (polylines p.1) (polylines p.2) col d := by
  obtain ⟨e,u⟩ := (constant_family a).calculates () col
  obtain ⟨k,q⟩ := eventually_atTop.1 u
  have t := Nat.le_mul_of_pos_left (k+1) (NeZero.pos n)
  have m := q (n*(k+1)-1) (by omega)
  have b : Reads (sample (n*(k+1)) (polylines p.1) (polylines p.2)) col d :=
    divide_reads a h (k+1)
  have w := same_sample b m.2 (lower_bound a.count _) (by omega)
  exact w.symm ▸ u

theorem polygon_iff (a : Admissible p) :
    Calculates (polylines p.1) (polylines p.2) col d ↔ Reads p col d := by
  refine ⟨fun h => ?_,polygon_reads a⟩
  obtain ⟨e,u⟩ := all_determined a col
  exact ((polygon_reads a u).unique h) ▸ u

variable {v w : C → Fin n → E3} {ε : ℝ}

theorem rounding_iff (q : FramedRounding v w ε) (col : C → D) (d : FramedLink D) :
    Calculates (fun c => curve (v c) ε) (fun c => curve (w c) ε) col d ↔
      Reads (v,w) col d := by
  have : PreconnectedSpace (Icc (0:ℝ) ε) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have a := q.width.1.le
  have x := (entire_rounding q).equivalent ⟨0,left_mem_Icc.mpr a⟩ ⟨ε,right_mem_Icc.mpr a⟩ col d
  have y := (vector_rounding q).equivalent 0 1 col d
  simp only [curve_zero,stripe_zero] at x
  simp only [linearPath_zero,linearPath_one] at y
  exact (x.trans y).symm.trans (polygon_iff (rounded_admissible q))

theorem rounded_calculates (q : FramedRounding v w ε) (col : C → D) :
    Calculates (fun c => curve (v c) ε) (fun c => curve (w c) ε) col
      (q.polygon.link col (countTurns v w)) := by
  rw [rounding_iff q]
  obtain ⟨d,r⟩ := all_determined (rounded_admissible q) col
  have e := r.eq q.polygon.regular q.polygon.count
  rw [read_eq q.polygon] at e
  rwa [e]

end LeanK6.Divisibility.LinkLimit
end

