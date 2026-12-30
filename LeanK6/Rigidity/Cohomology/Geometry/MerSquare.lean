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

public import LeanK6.Rigidity.Cohomology.Geometry.RingPath
public import LeanK6.Rigidity.Cohomology.Geometry.MerCorners

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! The local test loops may be taken in arbitrarily small parameter discs. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo
open Set Topology
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
open LeanK6.ColoredSpheres.Braid DiskBraids
variable {m : ℕ}
namespace PointCollisions
variable {l t : ℕ}
open Sheet

open scoped unitInterval
structure Scale where
  r : ℝ
  pos : 0 < r
  cap : r ≤ 1

namespace Scale
variable (s : Scale)

def a : Band :=
  ⟨⟨s.r,s.r⟩,by change -1 ≤ s.r; linarith [s.pos],s.cap,
    fun e => s.pos.ne' (congrArg Complex.re e)⟩
def b : Band :=
  ⟨⟨-s.r,s.r⟩,neg_le_neg s.cap,by change -s.r ≤ 1; linarith [s.pos],
    fun e => s.pos.ne' (congrArg Complex.im e)⟩
def c : Band :=
  ⟨⟨-s.r,-s.r⟩,neg_le_neg s.cap,by change -s.r ≤ 1; linarith [s.pos],
    fun e => (neg_ne_zero.mpr s.pos.ne') (congrArg Complex.re e)⟩
def d : Band :=
  ⟨⟨s.r,-s.r⟩,by change -1 ≤ s.r; linarith [s.pos],s.cap,
    fun e => s.pos.ne' (congrArg Complex.re e)⟩

def slope (u : I) := s.r*(1-2*u.val)
@[simp] theorem slope_zero : s.slope 0 = s.r := by simp [slope]
@[simp] theorem slope_one : s.slope 1 = -s.r := by simp [slope];ring

theorem slope_le (u : I) : |s.slope u| ≤ s.r := by
  rw [slope,abs_mul,abs_of_pos s.pos]
  exact mul_le_of_le_one_right s.pos.le (abs_le.mpr ⟨by linarith [u.property.2],
    by linarith [u.property.1]⟩)

theorem slope_small (u : I) : -1 ≤ s.slope u ∧ s.slope u ≤ 1 :=
  abs_le.mp ((s.slope_le u).trans s.cap)

def north : Path s.a s.b where
  toFun u := ⟨⟨s.slope u,s.r⟩,(s.slope_small u).1,(s.slope_small u).2,
    fun e => s.pos.ne' (congrArg Complex.im e)⟩
  source' := Subtype.ext (Complex.ext (s.slope_zero) rfl)
  target' := Subtype.ext (Complex.ext (s.slope_one) rfl)
  continuous_toFun := by apply Continuous.subtype_mk;unfold slope;apply planar <;>fun_prop

def west : Path s.b s.c where
  toFun u := ⟨⟨-s.r,s.slope u⟩,s.b.property.1,s.b.property.2.1,
    fun e => (neg_ne_zero.mpr s.pos.ne') (congrArg Complex.re e)⟩
  source' := Subtype.ext (Complex.ext rfl s.slope_zero)
  target' := Subtype.ext (Complex.ext rfl s.slope_one)
  continuous_toFun := by apply Continuous.subtype_mk;unfold slope;apply planar <;>fun_prop

def south : Path s.c s.d where
  toFun u := ⟨⟨-s.slope u,-s.r⟩,neg_le_neg (s.slope_small u).2,neg_le.mp (s.slope_small u).1,
    fun e => (neg_ne_zero.mpr s.pos.ne') (congrArg Complex.im e)⟩
  source' := Subtype.ext (Complex.ext (congrArg Neg.neg s.slope_zero) rfl)
  target' := Subtype.ext (Complex.ext ((congrArg Neg.neg s.slope_one).trans (neg_neg _)) rfl)
  continuous_toFun := by apply Continuous.subtype_mk;unfold slope;apply planar <;>fun_prop

def east : Path s.d s.a where
  toFun u := ⟨⟨s.r,-s.slope u⟩,s.a.property.1,s.cap,
    fun e => s.pos.ne' (congrArg Complex.re e)⟩
  source' := Subtype.ext (Complex.ext rfl (congrArg Neg.neg s.slope_zero))
  target' := Subtype.ext (Complex.ext rfl ((congrArg Neg.neg s.slope_one).trans (neg_neg _)))
  continuous_toFun := by apply Continuous.subtype_mk;unfold slope;apply planar <;>fun_prop

def square : Path s.a s.a :=
  (s.north.trans s.west).trans (s.south.trans s.east)

theorem small (u : I) : ‖(s.square u).val‖ ≤ s.r + s.r := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  have h := Set.mem_range_self (f:=s.square) u
  rw [square,Path.trans_range,Path.trans_range,Path.trans_range] at h
  rcases h with (⟨v,h⟩|⟨v,h⟩)|(⟨v,h⟩|⟨v,h⟩)
  · rw [square,← h]
    exact add_le_add (s.slope_le v) (abs_of_pos s.pos).le
  · rw [square,← h]
    exact add_le_add ((abs_neg s.r).trans (abs_of_pos s.pos)).le (s.slope_le v)
  · rw [square,← h]
    exact add_le_add ((abs_neg (s.slope v)).le.trans (s.slope_le v))
      ((abs_neg s.r).trans (abs_of_pos s.pos)).le
  · rw [square,← h]
    exact add_le_add (abs_of_pos s.pos).le ((abs_neg (s.slope v)).le.trans (s.slope_le v))

theorem local_square {N : Set ℂ} (h : N ∈ 𝓝 0) :
    ∃ s : Scale, ∀ u : I, (s.square u).val ∈ N := by
  obtain ⟨r,hr,hu⟩ := Metric.mem_nhds_iff.mp h
  let s : Scale := ⟨min 1 (r/3),lt_min one_pos (by linarith),min_le_left _ _⟩
  refine ⟨s, fun u => hu ?_⟩
  rw [Metric.mem_ball,dist_zero_right]
  exact (s.small u).trans_lt (by have : s.r ≤ r/3 := min_le_right _ _;linarith)

end Scale
end PointCollisions
end LeanK6.PeriodMaps.Sphere.Geo
