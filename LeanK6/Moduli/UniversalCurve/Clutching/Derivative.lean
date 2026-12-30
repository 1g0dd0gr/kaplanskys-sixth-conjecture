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

public import LeanK6.Moduli.UniversalCurve.Clutching.Velocities
public import LeanK6.Moduli.RootStacks.Equations.SewAssignments

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open Finset Topology Filter


namespace Clutch
open LeanK6.PeriodMaps.Spheres Moduli.Grafted
open Data.Moving Components

variable {m r t s n a : ℕ} {R S K : Type} [CommRing R] [CommRing S] [Field K]
variable {C : Tree t} {D : Tree s} {G : Tree n} {J : Join t s n a}
variable {x : Data t R} {y : Data s R} {z : Data n R}
variable {i j k b : Fin n}

open TrivSqZeroExt

namespace CutAxis
variable (A B : CutAxis J z) (w : Weld J x y z)
include w

theorem normal_tensor :
    A.chart.normalFactor B.chart =
      (A.at_high w).compare (B.at_high w) 1 * (A.at_low w).compare (B.at_low w) 1 := by
  let p := A.chart.deform (A.vanish w) 1 1
  let u := (A.at_high w).compare (B.at_high w) 1
  let v := (A.at_low w).compare (B.at_low w) 1
  let q := B.chart.deform (B.vanish w) u v
  have l : point p.point = point q.point :=
    congrArg Subtype.val (A.directions_change w B 1 1)
  have eq := (Components.chart_rule q (point p.point)).mp l
  have hx : p.point.AffineAt B.chart.top.a B.chart.top.b (inr u) :=
    (eval_finite _ B.chart.ik _).mp eq.1
  have hy : p.point.ReciprocalAt B.chart.bottom.a B.chart.bottom.b (inr v) :=
    (eval_reciprocal _ B.chart.ij _).mp eq.2
  rw [Seam.normalFactor,dite_eq_left (A.vanish w)]
  change (p.point.inverseValue B.chart.bottom).snd * (p.point.finiteValue B.chart.top).snd = _
  rw [AffineAt.value hx,ReciprocalAt.value hy,snd_inr,snd_inr,mul_comm]

theorem normal_comparison :
    A.chart.normalFactor B.chart =
      x.slope A.high B.high * y.slope B.low A.low := by
  rw [A.normal_tensor B w,At.compare_input,At.compare_output,mul_one,mul_one]

end CutAxis

open Sew

variable [Fact (2 ≤ t)] [Fact (2 ≤ s)]

def graftAxis [Algebra ℂ R] (h : Grafted J C D G) (u : Coarse C R) (v : Coarse D R) :
    CutAxis J (Data.coordinates (weld h u v)) where
  chart := Seam.ofTree (Data.fits _) (h.inNode Fact.out (D.top Fact.out))
  side i := by
    change i ∈ innerSet J univ ↔ i ∈ run n a s
    rw [mem_innerSet]
    simp only [mem_univ,and_true]

theorem high_project [Algebra ℂ R] (h : Grafted J C D G) (u : Coarse C R) (v : Coarse D R) :
    (graftAxis h u v).high = Focus.project (seam_high h Fact.out Fact.out).visible := rfl

theorem low_project [Algebra ℂ R] (h : Grafted J C D G) (u : Coarse C R) (v : Coarse D R) :
    (graftAxis h u v).low = Focus.project (seam_low h Fact.out Fact.out).visible := rfl

theorem origin_graft [Algebra ℂ R] (h : Grafted J C D G) (u : Coarse C R) (v : Coarse D R) :
    Data.coefficient (Data.fits (weld h u v)) (Band.node J) = 0 := by
  rw [Band.node,Data.coefficient,Sum.elim_inr,dite_eq_left (Band.seam_vertices J h),
    Universal.parameterOf_eq]
  exact (graftAxis h u v).parameter (from_chart h u v)

end Clutch

end LeanK6.Divisibility.RootAlgebra.Ratios
end
