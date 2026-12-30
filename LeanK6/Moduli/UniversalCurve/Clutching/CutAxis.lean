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

public import LeanK6.Moduli.UniversalCurve.Clutching.Inclusions
public import LeanK6.Moduli.RootStacks.Ratios.RatioLaw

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

structure CutAxis (J : Join t s n a) (z : Data n R) where
  chart : Seam z
  side : ∀ i, i ∈ chart.side ↔ i ∈ run n a s

namespace CutAxis
variable (A : CutAxis J z)

theorem first : A.chart.i ∈ run n a s := (A.side _).mp A.chart.first
theorem second : A.chart.j ∈ run n a s := (A.side _).mp A.chart.second
theorem other : A.chart.k ∉ run n a s := mt (A.side _).mpr A.chart.other
theorem split : ¬ (A.chart.i ∈ run n a s ∧ A.chart.k ∈ run n a s) := fun h => A.other h.2

def high : Distance t := ⟨_,_,J.out_ne A.chart.ik A.split⟩
def low : Distance s := ⟨_,_,J.into_ne A.chart.ij A.first A.second⟩

theorem high_origin : A.high.a = peg J := (out_eq J _).mpr A.first

def pull (f : R →+* S) : CutAxis J (z.push f) where
  chart := A.chart.pull f
  side := A.side

variable (w : Weld J x y z)
include w

theorem vanish : A.chart.t = 0 :=
  A.chart.parameter.unique (w.duplicate_zero A.chart.ik A.split (J.out_same A.second A.first))

theorem parameter : A.chart.smoothing = 0 := A.chart.smoothing_eq.trans (A.vanish w)

theorem at_low : At y none A.low := by
  intro j
  have r := A.chart.lower ((A.side _).mpr (inMap_mem J j))
  have h := w.inside A.chart.ij A.first A.second (inMap_mem J j)
  rw [in_choice] at h
  have g : y.Reads A.low.a j A.low.b (z.read A.chart.i (inMap J j) A.chart.j) :=
    substituting h r
  exact Data.reads g.unit

theorem at_high : At x (some (peg J)) A.high := by
  constructor
  · rw [← A.high_origin]
    exact Data.reads (Data.Reads.zero _ _ _).unit
  intro j e
  have hj : outMap J j ∉ run n a s := fun r =>
    e (((out_eq J _).mpr r).symm.trans (out_choice J j))
  have h := mt (A.side _).mp hj
  have g := w.outside (A.chart.outside h) (fun l => hj l.2) A.chart.k
  rw [out_choice,show J.out A.chart.i = peg J from A.high_origin] at g
  have r : x.Reads (peg J) A.high.b j (z.read A.chart.i A.chart.k (outMap J j)) :=
    substituting g (A.chart.upper h)
  constructor
  · rw [A.high_origin]
    exact Data.reads (Data.Reads.zero _ _ _).unit
  exact Data.reads r.unit

theorem high_coordinate (p : Data.Curve z) :
    eval A.chart.ik p = eval A.high.ne (w.select_left.contract p) :=
  w.eval_out p _ A.split

theorem low_coordinate (p : Data.Curve z) :
    eval A.chart.ij p = eval A.low.ne (w.select_right.contract p) :=
  w.eval_in p _ A.first A.second

def origin : A.chart.Chart where
  x := 0
  y := 0
  product := (mul_zero _).trans (A.vanish w).symm
  inside _ _ := by simp
  outside _ _ := by simp

theorem node_origin : w.node = point (A.origin w).point := by
  apply (Components.chart_rule _ _).mpr
  constructor
  · change eval A.chart.ik (w.right _) = PLine.affine 0
    rw [A.high_coordinate w,(w.split_right _).1]
    apply (eval_finite _ _ _).mpr
    rw [← A.high_origin]
    exact Data.Reads.zero x A.high.a A.high.b
  · change eval A.chart.ij (w.right _) = PLine.infinity
    rw [A.low_coordinate w,(w.split_right _).2]
    exact (eval_infinite _ _).mpr rfl

end CutAxis

end Clutch

end LeanK6.Divisibility.RootAlgebra.Ratios
end
