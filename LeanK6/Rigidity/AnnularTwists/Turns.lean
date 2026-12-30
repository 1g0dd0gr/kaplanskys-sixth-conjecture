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

public import LeanK6.Rigidity.AnnularTwists.ShrinkPath
public import LeanK6.Rigidity.Cohomology.Sphere.RadialPower

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 130000
set_option synthInstance.maxSize 7800
set_option maxRecDepth 5600

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
open Filter Topology Metric Set
open ColoredDisk ColoredDisk.FramedLifts Endpoint
open scoped Classical unitInterval OnePoint

open LeanK6.PeriodMaps.Atlas
open LeanK6.ColoredSpheres.Braid
open Rotate

variable {m : ℕ} {a : ℝ} {S : Finset (Fin m)}

theorem circle_power (p : Path (1 : Circle) 1) :
    ∃ j : ℤ, PathClasses.loop p = (PathClasses.loop positiveCircle)^j := by
  obtain ⟨j,e⟩ := SNC.circleWind.surjective (PathClasses.loop p)
  refine ⟨j.toAdd,?_⟩
  rw [← e,SNC.positiveCircle_angular,← SNC.circleWind_step,← map_zpow,← ofAdd_zsmul,zsmul_one]
  rfl

theorem spin_power (x : Cell (regions S 0 a)) (p : Path (1 : Circle) 1) :
    ∃ j : ℤ, PathClasses.loop p = (PathClasses.loop positiveCircle)^j ∧
      PathClasses.loop (spin x p) = (PathClasses.loop (rigid S 0 x))^j := by
  obtain ⟨j,h⟩ := circle_power p
  refine ⟨j,h,?_⟩
  have e := congrArg (SNC.pushAt (atConfig S 0 x) (rotated_one S 0 x)) h
  rw [map_zpow,SNC.pushAt_loop,SNC.pushAt_loop] at e
  exact e

theorem read_power {x : Conf m} {p q : Path x x} {j : ℤ}
    (e : PathClasses.loop p = (PathClasses.loop q)^j) :
    readOrdered p = readOrdered q ^ j := by
  let F := ((Sheet.atlas m).holonomy (Geo.q x)).comp
    (Geo.push (full m).cont x)
  have h (a : Path x x) : F (PathClasses.loop a) = (readOrdered a)⁻¹ := rfl
  have k := congrArg F e
  rw [map_zpow,h,h,inv_zpow] at k
  exact inv_injective k

theorem Scale.read_spin {U : Set TwoSphere} {G : ℂ → ℂ} {b Q : ℝ}
    {r : Fin m → ℝ} (hr : Scale S a b Q r) (D : Distortion G Q)
    (f : Fixed U G) (h : Zone U a b) :
    ∃ j : ℤ, PathClasses.loop (D.common f h) = (PathClasses.loop positiveCircle)^j ∧
      readOrdered (f.loop (hr.conf D.gt) (hr.fixed f h)) =
      readOrdered (rigid S 0 (hr.atCell D.gt h.le)) ^ j := by
  obtain ⟨H⟩ := hr.spin_path D f h
  obtain ⟨j,k,e⟩ := spin_power (hr.atCell D.gt h.le) (D.common f h)
  exact ⟨j,k,read_power ((PathClasses.hom H).trans e)⟩

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
end
