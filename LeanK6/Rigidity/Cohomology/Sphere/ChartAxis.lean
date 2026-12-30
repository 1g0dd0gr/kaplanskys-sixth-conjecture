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

public import Mathlib.Tactic.LinearCombination
public import LeanK6.Rigidity.Cohomology.Sphere.LocWrap

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Positive coordinate orientation. Our parameter starts at one, while
the punctured-plane atlas takes its base point at the imaginary unit. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo
open Set Topology
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
variable {m : ℕ}
namespace Latitude
open Atlas Punctures

open Filter
open scoped unitInterval
variable {n : ℕ}

namespace Parameter
open Ramification Atlas.PathClasses

def rotate (z : Needle) : Needle := ⟨Complex.I*z.val,mul_ne_zero Complex.I_ne_zero z.property⟩

theorem rotate_cont : Continuous rotate := (continuous_const.mul continuous_subtype_val).subtype_mk _
theorem rotate_base : rotate star = one.upper := Subtype.ext (mul_one _)

def factor (t : I) (z : Needle) := (1-t.val) + t.val * ‖z.val‖⁻¹

theorem factor_pos (t : I) (z : Needle) : 0 < factor t z := by
  by_cases h : t.val = 0
  · simp [factor,h]
  exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr t.property.2)
    (mul_pos (lt_of_le_of_ne t.property.1 (Ne.symm h))
      (inv_pos.mpr (norm_pos_iff.mpr z.property)))

def radial (t : I) (z : Needle) : Needle :=
  ⟨(factor t z : ℂ) * z.val,mul_ne_zero
    (Complex.ofReal_ne_zero.mpr (factor_pos t z).ne') z.property⟩

theorem radial_cont : Continuous (Function.uncurry radial) := by
  apply Continuous.subtype_mk
  exact (Complex.continuous_ofReal.comp ((continuous_const.sub continuous_fst.subtype_val).add
    (continuous_fst.subtype_val.mul (continuous_snd.subtype_val.norm.inv₀
      (fun x => norm_ne_zero_iff.mpr x.2.property))))).mul continuous_snd.subtype_val

@[simp] theorem radial_base (t) : radial t one.upper = one.upper := by
  have e : ‖one.upper.val‖ = 1 := Complex.norm_I
  apply Subtype.ext
  simp [radial,factor,e]

@[simp] theorem radial_zero (z) : radial 0 z = z := by
  apply Subtype.ext
  simp [radial,factor]

theorem radial_one (z) : radial 1 z = rotate (bead z) := by
  apply Subtype.ext
  change (factor 1 z : ℂ) * z.val =
    Complex.I * ((‖z.val‖:ℂ)⁻¹ * (-Complex.I * z.val))
  simp [factor]
  linear_combination ((‖z.val‖:ℂ)⁻¹ * z.val) * Complex.I_sq

def radial_homotopy (p : Path one.upper one.upper) :
    p.Homotopy (((p.map bead_cont).cast bead_base.symm bead_base.symm).map rotate_cont
      |>.cast rotate_base.symm rotate_base.symm) where
  toFun x := radial x.1 (p x.2)
  continuous_toFun := radial_cont.comp (continuous_fst.prodMk (p.continuous.comp continuous_snd))
  map_zero_left t := radial_zero _
  map_one_left t := radial_one _
  prop' t s hs := by
    change radial t (p s) = p s
    rcases hs with h|h
    · rw [h,Path.source,radial_base]
    · rw [mem_singleton_iff.mp h,Path.target,radial_base]

theorem positive : aim rotate_cont rotate_base (loop unitLoop) = rotation := by
  rw [aim_loop,rotation_door]
  exact (PathClasses.hom (radial_homotopy Block.ringPath)).symm

end Parameter
end Latitude
end LeanK6.PeriodMaps.Sphere.Geo
