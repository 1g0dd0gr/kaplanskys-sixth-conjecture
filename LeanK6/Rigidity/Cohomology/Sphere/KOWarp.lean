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

public import LeanK6.Rigidity.Cohomology.Sphere.PetalUnit

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic.Optic
open Set Topology Filter
set_option maxHeartbeats 650000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4600
set_option synthInstance.maxHeartbeats 110000
set_option linter.unusedSectionVars false

open scoped unitInterval
open LeanK6.ColoredSpheres.Braid DiskBraids
open Geo Geo.PointCollisions Geo.Sheet Geo.Petal.Pulse Pencil Atlas
set_option linter.unusedVariables false


namespace Meridian

def bulk : Scale := ⟨1,one_pos,le_rfl⟩

theorem bulk_value (t : I) : (bulk.square t).val = (Rail.square t).val := by
  simp only [Scale.square,Rail.square,Path.trans_apply]
  split_ifs <;> apply Complex.ext <;>
    simp [Scale.north,Scale.west,Scale.south,Scale.east,Scale.slope,bulk,
      Rail.north,Rail.west,Rail.south,Rail.east,Rail.h]

theorem real_control (z : ℂ) (h : ‖z‖ ≤ 1) : -1 ≤ z.re ∧ z.re ≤ 1 :=
  abs_le.mp ((Complex.abs_re_le_norm z).trans h)

theorem unit_control (t : I) : -1 ≤ (unit t).re ∧ (unit t).re ≤ 1 :=
  real_control _ (unit_norm t).le

def band (u t : I) : Band :=
  ⟨drift u t,by
      have a := (bulk.square t).property.1
      rw [bulk_value] at a
      simp [drift]; nlinarith [u.property.1,u.property.2,(unit_control t).1]
    ,by
      have a := (bulk.square t).property.2.1
      rw [bulk_value] at a
      simp [drift]; nlinarith [u.property.1,u.property.2,(unit_control t).2]
    ,drift_ne u t⟩

theorem band_cont : Continuous (Function.uncurry band) := drift_cont.subtype_mk _

theorem first (t : I) : band 0 t = bulk.square t :=
  Subtype.ext ((drift_zero t).trans (bulk_value t).symm)

theorem anchor (u : I) : 0 < (band u 0).val.re := by
  change 0 < (drift u 0).re
  rw [drift,Rail.square.source,unit_start]
  simp [Rail.a]

def contact := band 1 0

def rim : Path contact contact :=
  ⟨⟨band 1,band_cont.comp (continuous_const.prodMk continuous_id)⟩,rfl,
    Subtype.ext (end_drift _)⟩

theorem rim_val (t : I) :
    (rim t).val = Complex.exp ((t.val:ℂ) * (2 * Real.pi * Complex.I)) := by
  change drift 1 t = _
  rw [drift_one,unit,arg]
  congr 1
  push_cast
  ring

end Meridian
end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic.Optic
