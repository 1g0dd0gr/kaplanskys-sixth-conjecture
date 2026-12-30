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

public import LeanK6.Rigidity.PeripheralLoops.Identify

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

open RootForms.Collar RealLift PowerSumCurve
variable {r : ℕ} [NeZero r]

namespace Plane
open Paths
open scoped ComplexConjugate

def exterior (s : I) : ℂ := 1/2 + conj (winding 1 s)

theorem exterior_avoids (s : I) : exterior s ≠ 0 ∧ exterior s ≠ 1 := by
  have m : ‖exterior s - 1/2‖ = 1 := by
    rw [exterior,add_sub_cancel_left,Complex.norm_conj,← lift_power 1,norm_pow,norm_lift,one_pow]
  constructor
  · intro e
    rw [e,zero_sub,norm_neg] at m
    norm_num at m
  intro e
  rw [e,show (1 : ℂ)-1/2 = 1/2 by ring] at m
  norm_num at m

theorem inverse_wind (s : I) : (winding 1 s)⁻¹ = conj (winding 1 s) := by
  have h : ‖winding 1 s‖ = 1 := by rw [← lift_power 1,norm_pow,norm_lift,one_pow]
  rw [Complex.inv_def,Complex.normSq_eq_norm_sq,h]
  simp

def large : {p : Path (outside true) (outside true) //
    ∀ s, ((p s).val - 1/2)⁻¹ = winding 1 s} := by
  let p : Path (outside true) (outside true) := {
    toFun s := ⟨exterior s,exterior_avoids s⟩
    continuous_toFun := by apply Continuous.subtype_mk; unfold exterior winding; fun_prop
    source' := Subtype.ext (by norm_num [outside,exterior,winding])
    target' := Subtype.ext (by norm_num [outside,exterior,winding,Complex.exp_two_pi_mul_I]) }
  refine ⟨p,fun s => ?_⟩
  change (exterior s - 1/2)⁻¹ = _
  rw [exterior,add_sub_cancel_left,← inverse_wind,inv_inv]

theorem twice : conj (2:ℂ) = 2 := by rw [← one_add_one_eq_two,map_add,map_one]

theorem large_value (s : I) :
    (large.val s).val = 1/2 + 2*conj (circle 1 s) := by
  have h := congrArg Inv.inv (large.property s)
  rw [inv_inv,inverse_wind] at h
  rw [← sub_eq_iff_eq_add',h,circle]
  simp [twice]

theorem large_turn : large.val (left 1) = outside false := by
  apply Subtype.ext
  rw [large_value,circle,left_exp]
  norm_num [Complex.exp_pi_mul_I,outside,twice]

def low : Path (outside true) (outside false) where
  toFun t := large.val (left t)
  continuous_toFun := large.val.continuous.comp left.continuous
  source' := by rw [left_zero,Path.source]
  target' := large_turn

def high : Path (outside false) (outside true) where
  toFun t := large.val (right t)
  continuous_toFun := large.val.continuous.comp right.continuous
  source' := by rw [← together,large_turn]
  target' := by rw [right_one,Path.target]

theorem halves : low.trans high = large.val := by
  apply Path.ext
  funext t
  rw [Path.trans_apply]
  split
  · apply congrArg large.val
    apply Subtype.ext
    change (2*(t:ℝ))/2 = _
    ring
  · apply congrArg large.val
    apply Subtype.ext
    change (1+(2*(t:ℝ)-1))/2 = _
    ring

theorem low_sheet (s : I) : low s ∈ sheet true := by
  by_cases h : s = 0
  · rw [h,Path.source]; exact .inl (away _)
  by_cases u : s = 1
  · rw [u,Path.target]; exact .inl (away _)
  change inside true (large.val (left s)).val
  right
  rw [large_value]
  simp [sign,Complex.mul_im,left_im]
  linarith [positive s h u]

theorem high_sheet (s : I) : high s ∈ sheet false := by
  by_cases h : s = 0
  · rw [h,Path.source]; exact .inl (away _)
  by_cases u : s = 1
  · rw [u,Path.target]; exact .inl (away _)
  change inside false (large.val (right s)).val
  right
  rw [large_value]
  simp [sign,Complex.mul_im,right_im]
  linarith [positive s h u]

def outer : Loops :=
  let p := reach (both.mpr (away true)).1
  p ≫ walk large.val ≫ Groupoid.inv p

theorem outer_eq : outer = (circuit false * circuit true)⁻¹ := by
  have a := along low low_sheet (both.mpr (away true)).2 (both.mpr (away false)).2
  have d := along high high_sheet (both.mpr (away false)).1 (both.mpr (away true)).1
  rw [outer,← halves,walk_trans,circuit,circuit,identified,identified]
  change _ = (switch (away false) * (switch (away true))⁻¹)⁻¹
  rw [mul_inv_rev,inv_inv]
  have e : walk low ≫ walk high =
      Groupoid.inv (reach (both.mpr (away true)).2) ≫ reach (both.mpr (away false)).2 ≫
        Groupoid.inv (reach (both.mpr (away false)).1) ≫ reach (both.mpr (away true)).1 := by
    apply (cancel_epi (reach (both.mpr (away true)).2)).mp
    rw [← Category.assoc,a,← Category.assoc,Groupoid.comp_inv,Category.id_comp,
      ← d]
    simp only [Groupoid.inv_eq_inv,IsIso.inv_hom_id_assoc]
  rw [e]
  change _ = switch (away true) ≫ (switch (away false))⁻¹
  simp only [switch,Category.assoc,Groupoid.vertexGroup.inv_eq_inv,Groupoid.inv_eq_inv,
    IsIso.inv_comp,IsIso.inv_inv,IsIso.hom_inv_id,Category.comp_id]

end Plane

end LeanK6.Divisibility.BoundaryRigidity.Peripheral
end
