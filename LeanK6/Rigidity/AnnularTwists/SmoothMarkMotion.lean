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

public import LeanK6.Rigidity.AnnularTwists.Rotation
public import LeanK6.Rigidity.TangentDirections.SmoothClasses

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 8400
set_option maxRecDepth 4700

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
open Filter Topology Metric Set
open ColoredDisk ColoredDisk.FramedLifts Endpoint
open scoped Classical unitInterval ContDiff

open LeanK6.PeriodMaps.Atlas
open LeanK6.ColoredSpheres.Braid DiskBraids DiskBraids.Cable
open Rotate Latitude
open Atlas.Punctures

open Tangent

variable {α : Type*} (p : List α)

structure SmoothRotation (i : Fin p.length) (F : I → Ambient) (a : Path one.upper one.upper) : Prop where
  once : a.Homotopic expAtI
  smooth : Smooth.Joint F
  diffeo : ∀ t, Smooth.Diffeo (F t)
  start : F 0 = 1
  vector : ∀ (t : I) (j : Fin p.length), Smooth.Pushes (location p j) (location p j)
    Complex.I (if j = i then (a t).val else Complex.I) (F t)

def smoothMarks : Set (SmoothTangentClasses p) :=
  {g | ∃ (f : tangentHomeos p) (i : Fin p.length) (F : I → Ambient)
      (a : Path one.upper one.upper),
    SmoothRotation p i F a ∧ F 1 = f.val ∧ smoothClassOf p f = g}

namespace SmoothRotation

variable {p} {i : Fin p.length} {F : I → Ambient} {a : Path one.upper one.upper}

theorem fixed (h : SmoothRotation p i F a) (t : I) (j : Fin p.length) :
    F t (location p j) = (location p j : TwoSphere) := (h.vector t j).mark

theorem positive (h : SmoothRotation p i F a) : ∀ t, Smooth.Positive (F t) :=
  h.smooth.positive h.diffeo h.start (fun t => h.fixed t i)

def speed (a : Path one.upper one.upper) (i j : Fin p.length) (t : I) : ℂ :=
  (if j = i then (a t).val else Complex.I) / Complex.I

theorem speed_continuous (a : Path one.upper one.upper) (i j : Fin p.length) :
    Continuous (speed a i j) := by
  unfold speed
  by_cases h : j = i
  · simp only [ite_eq_left h]
    exact a.continuous.subtypeVal.div_const _
  simp only [ite_eq_right h]
  exact continuous_const

theorem speed_ne (a : Path one.upper one.upper) (i j : Fin p.length) (t : I) :
    speed a i j t ≠ 0 := by
  apply div_ne_zero _ Complex.I_ne_zero
  split
  · exact (a t).property
  exact Complex.I_ne_zero

theorem speed_off {j : Fin p.length} (h : j ≠ i) (a : Path one.upper one.upper) (t : I) :
    speed a i j t = 1 := by rw [speed,ite_eq_right h,div_self Complex.I_ne_zero]

theorem speed_on (i : Fin p.length) (t : I) :
    speed expAtI i i t = (positiveCircle t : ℂ) := by
  rw [speed,ite_eq_left rfl]
  change (Complex.I * Petal.Pulse.unit t) / Complex.I =
    (Circle.exp (2*Real.pi*t.val) : ℂ)
  rw [mul_div_cancel_left₀ _ Complex.I_ne_zero,Circle.coe_exp]
  rfl

end SmoothRotation

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
end
