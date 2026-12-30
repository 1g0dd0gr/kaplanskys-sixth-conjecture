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

public import LeanK6.Moduli.RootStacks.Fibers.Seam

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
open LeanK6.PeriodMaps.Spheres
open Finset Topology Filter


variable {m r : ℕ} {T U : Tree m}
variable {R S : Type} [CommRing R] [CommRing S]
variable {i j k a b : Fin m} {u v w : R}

namespace Data

namespace Moving
variable {d : Data m R}

namespace Seam
variable (C : Seam d)

def apart (a b : Fin m) := 1 - C.invHigh b * (C.t * C.low a)

theorem mixed (ha : a ∈ C.side) (hb : b ∉ C.side) (hc : k ∈ C.side) :
    d.den a k b * (C.invHigh b * (C.t * (C.low k - C.low a))) =
      d.num a k b * C.apart a b := by
  have r := difference (C.outside hb) (C.separated ha hb)
    (C.cross ha hb) (Reads.one d (C.outside hb)) (C.cross hc hb)
  unfold apart
  linear_combination r

theorem external_law (ha : a ∈ C.side) (hb : b ∉ C.side) (hc : k ∉ C.side) :
    d.den a k b * C.invHigh b * C.apart a k =
      d.num a k b * C.invHigh k * C.apart a b := by
  have r := (marked d (some k)).change (C.outside hb) (C.separated ha hb)
    (C.cross ha hb) (Reads.one d (C.outside hb))
  let z := C.invHigh b * (C.t * C.low a)
  change d.num C.i k b * d.den a k b =
    (z * d.den a k b + (1-z) * d.num a k b) * d.den C.i k b at r
  have p := eliminate (d.coprime C.i k b)
    ((C.upper_law hb hc).trans (mul_comm _ _)) r
  unfold apart
  dsimp only [z] at p
  linear_combination p

def coeff (x : R) (b : Fin m) := if b ∈ C.side then 1 else x * C.invHigh b

def diff (y : R) (a b : Fin m) :=
  if b ∈ C.side then (C.low b - C.low a) * y else C.apart a b

theorem mixed_law (x y : R) (e : x * y = C.t)
    (ha : a ∈ C.side) (hb : b ∉ C.side) (hc : k ∈ C.side) :
    d.den a k b * (C.coeff x b * C.diff y a k) =
      d.num a k b * (C.coeff x k * C.diff y a b) := by
  rw [coeff,ite_eq_right hb,coeff,ite_eq_left hc,diff,ite_eq_left hc,diff,ite_eq_right hb]
  linear_combination C.mixed ha hb hc + d.den a k b*C.invHigh b*(C.low k-C.low a)*e

theorem branch_law (x y : R) (e : x * y = C.t) (ha : a ∈ C.side)
    (g : a ≠ b) (l : a ≠ k) :
    d.den a k b * (C.coeff x b * C.diff y a k) =
      d.num a k b * (C.coeff x k * C.diff y a b) := by
  by_cases hb : b ∈ C.side
  · by_cases hc : k ∈ C.side
    · simp only [coeff,diff,ite_eq_left hb,ite_eq_left hc]
      linear_combination y*C.lower_law ha hb hc g
    have r := C.mixed_law x y e ha hc hb
    exact eliminate (d.coprime a b k) (d.reciprocal g l).symm (r.symm.trans (mul_comm _ _))
  by_cases hc : k ∈ C.side
  · exact C.mixed_law x y e ha hb hc
  simp only [coeff,diff,ite_eq_right hb,ite_eq_right hc]
  linear_combination x*C.external_law ha hb hc

end Seam
end Moving

end Data

end LeanK6.Divisibility.RootAlgebra.Ratios
end
