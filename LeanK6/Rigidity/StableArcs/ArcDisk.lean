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

public import LeanK6.Rigidity.StableArcs.ArcDivisor

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 6400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.MonodromyArithmetic.StableArc
open RootAlgebra RootAlgebra.Ratios
open Moduli Moduli.Tree
open scoped Classical
open Finset

variable {m : ℕ} {i j k a b : Fin m} {R : Type} [CommRing R]

open LeanK6.PeriodMaps LeanK6.PeriodMaps.Sphere
open Geo Geo.SphericalChart ColoredDisk ColoredDisk.FramedLifts LocalSystems.Arithmetic.Curve
open Geo.PointCollisions Geo.Rotate.Node Geo.Latitude Geo.Latitude.Ramification
open Polynomial
open NodeFamily
variable {α : Type*} (p : List α) (x : LocalSystems.Tests p)

namespace Labels
variable {p x} (L : Labels p x m) (F : Smoothing p x) (Y : L.family.Model (L.vectors F))

variable (l : ℕ)

def readings (t : ℂ) (j : RawSlot p.length) : ℂ := Parameter.read (L.slots F Y j) (t ^ l)

theorem meromorphic (j : RawSlot p.length) :
    MeromorphicAt (fun t => L.readings F Y l t j) 0 := by
  have h : ‖(0 : ℂ) ^ l‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (by simp)
  have a := Parameter.analytic (L.slots F Y j) (disk_inside F _ h)
  exact (a.comp (f := fun t : ℂ => t ^ l) (x := 0) (analyticAt_id.pow l)).meromorphicAt

theorem readings_eq (t : Arc.Rim) :
    rawPoint p (curve p x l t) = L.readings F Y l t.val := by
  let u := Arc.power l t
  have e : rawPoint p (curve p x l t) = rawPoint p (curve p x 1 u) := by
    simp only [nodeRaw_eq,nodeRaw,u,Arc.power,pow_one]
  rw [e]
  have h := disk_inside F u.val u.property.2
  funext j
  change rawPoint p (curve p x 1 u) j = Parameter.read (L.slots F Y j) u.val
  rw [Parameter.read_eq _ h]
  rcases j with i|i
  · rw [L.place_formula F Y,regular,Parameter.value_poly,position_value]
    exact congrFun (F.affine u) i
  · refine (recover p x u.property.1 (F.tangents u i)).trans ?_
    rw [L.tangent_formula F Y,map_mul,regular,Parameter.value_poly,eval_C,tv]
    by_cases g : moving p x i
    · rw [ite_eq_left g,ite_eq_left g,Parameter.value_poly,delta_value]
    · rw [ite_eq_right g,ite_eq_right g,map_one,mul_one]

end Labels

end LeanK6.Divisibility.MonodromyArithmetic.StableArc
end
