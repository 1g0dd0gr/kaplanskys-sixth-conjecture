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

public import LeanK6.Rigidity.PeripheralLoops.Paths

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.BoundaryRigidity.Peripheral

open CategoryTheory Topology Filter
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open Moduli Orbifold
open scoped unitInterval Classical



namespace Plane

abbrev P := {z : ℂ // z ≠ 0 ∧ z ≠ 1}

def sign (b : Bool) : ℝ := if b then -1 else 1

theorem sign_sq (b : Bool) : sign b * sign b = 1 := by cases b <;> norm_num [sign]

def clear (z : ℂ) : Prop := z.re ≠ 0 ∧ z.re ≠ 1

def inside (b : Bool) (z : ℂ) : Prop := clear z ∨ 0 < sign b * z.im

theorem allowed {b : Bool} {z : ℂ} (h : inside b z) : z ≠ 0 ∧ z ≠ 1 := by
  constructor <;> rintro rfl <;> simp [inside,clear] at h

def sheet (b : Bool) : Set P := {p | inside b p.val}

theorem both {z : P} : z ∈ sheet false ∧ z ∈ sheet true ↔ clear z.val := by
  change (inside false z.val ∧ inside true z.val) ↔ _
  simp only [inside,sign,Bool.false_eq_true,↓reduceIte,one_mul,neg_mul]
  constructor
  · rintro ⟨h | h, k | k⟩ <;> first | assumption | linarith
  exact fun h => ⟨.inl h,.inl h⟩

theorem open_sheet (b : Bool) : IsOpen (sheet b) := by
  have r : Continuous (fun p : P => p.val.re) := Complex.continuous_re.comp continuous_subtypeVal
  have i : Continuous (fun p : P => p.val.im) := Complex.continuous_im.comp continuous_subtypeVal
  exact ((isOpen_ne_fun r continuous_const).inter (isOpen_ne_fun r continuous_const)).union
    (isOpen_lt continuous_const (continuous_const.mul i))

theorem cover (z : P) : ∃ b, z ∈ sheet b := by
  rcases lt_trichotomy 0 z.val.im with h|h|h
  · exact ⟨false,.inr (by simpa [sign] using h)⟩
  · exact ⟨false,.inl ⟨fun e => z.property.1 (Complex.ext e h.symm),
      fun e => z.property.2 (Complex.ext e h.symm)⟩⟩
  · exact ⟨true,.inr (by simpa [sign] using h)⟩

def join (x y : ℝ) : ℂ := ↑x + ↑y * Complex.I

@[simp] theorem join_re (x y : ℝ) : (join x y).re = x := by simp [join]

@[simp] theorem join_im (x y : ℝ) : (join x y).im = y := by simp [join]

def over {b : Bool} {z : ℂ} (h : inside b z) : ↥(sheet b) :=
  ⟨⟨z,allowed h⟩,h⟩

theorem keep {b : Bool} {z : ℂ} (h : inside b z) (t : I) :
    inside b (join z.re ((1-(t:ℝ))*z.im + (t:ℝ)*sign b)) := by
  rcases h with h|h
  · exact .inl (by simpa [clear] using h)
  right
  rw [join_im,show sign b * ((1-(t:ℝ))*z.im + (t:ℝ)*sign b) =
    (1-(t:ℝ)) * (sign b * z.im) + (t:ℝ)*(sign b * sign b) from by ring,sign_sq,mul_one]
  by_cases e : (t:ℝ) = 0
  · simpa [e]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr t.property.2) h.le)
    (lt_of_le_of_ne t.property.1 (Ne.symm e))

theorem keep_top (b : Bool) (u : ℝ) : inside b (join u (sign b)) :=
  .inr (by rw [join_im,sign_sq];exact zero_lt_one)

def top (b : Bool) : C(↥(sheet b),↥(sheet b)) :=
  ⟨fun p => over (keep_top b p.val.val.re),by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    unfold join
    fun_prop⟩

def vertical (b : Bool) : (ContinuousMap.id ↥(sheet b)).Homotopy (top b) where
  toFun p := over (keep p.2.property p.1)
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    unfold join
    fun_prop
  map_zero_left z := by
    apply Subtype.ext
    apply Subtype.ext
    apply Complex.ext <;> simp [over]
  map_one_left z := by
    apply Subtype.ext
    apply Subtype.ext
    simp [over,top]

def horizontal (b : Bool) :
    (top b).Homotopy (ContinuousMap.const _ (over (keep_top b 0))) where
  toFun p := over (keep_top b ((1-(p.1:ℝ))*p.2.val.val.re))
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    unfold join
    fun_prop
  map_zero_left z := by
    apply Subtype.ext
    apply Subtype.ext
    simp [over,top]
  map_one_left z := by
    apply Subtype.ext
    apply Subtype.ext
    simp [over]

instance (b : Bool) : ContractibleSpace ↥(sheet b) :=
  (contractible_iff_id_nullhomotopic _).mpr ⟨_,⟨(vertical b).trans (horizontal b)⟩⟩

end Plane

end LeanK6.Divisibility.BoundaryRigidity.Peripheral
end
