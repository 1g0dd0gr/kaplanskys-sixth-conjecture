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

public import LeanK6.Rigidity.Cohomology.Geometry.MerSquare

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Computation of full-twist monodromy by chart transitions along paths. -/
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

open Atlas
variable {u v : Points m}

theorem clear (h : u ∈ U (horizontal m)) : gauge (horizontal m) u = 1 := by
  obtain ⟨x,hx,rfl⟩ := h
  rw [gauge_q hx,sorted (x:=x) (g:=1) hx,positive.one]

theorem clear_path (p : Path u v) (h : ∀ t, p t ∈ U (horizontal m)) :
    (atlas m).T p = 1 := by
  rw [Atlas.Charts.in_chart _ p _ h,Atlas.Charts.val]
  change (gauge (horizontal m) u)⁻¹ * gauge (horizontal m) v = 1
  rw [clear (show u ∈ U (horizontal m) by simpa only [p.source] using h 0),
      clear (show v ∈ U (horizontal m) by simpa only [p.target] using h 1),inv_one,one_mul]

theorem reindexed {c : Sheet m} {x : Conf m} (g : Perm m) (h : permute g x ∈ area c) :
    gauge c (q x) = positive (g⁻¹ * rank x) := by
  rw [← q_permute g x,gauge_q h,rank_permute]

def image (m l t : ℕ) : Band → Points m := q ∘ entry m l t

theorem image_cont (m l t : ℕ) : Continuous (image m l t) :=
  (full m).cont.comp (entry_cont m l t)

variable (h₀ : l+t ≤ m) (s : Scale)

theorem north (h₀ : l+t ≤ m) :
    (atlas m).T (s.north.map (image_cont m l t)) = positive (mirror h₀) := by
  rw [Charts.in_chart _ _ (tier m l t) (fun u => down (top (s.north u) s.pos)),
    Charts.val]
  change (gauge (tier m l t) (q (entry m l t s.a)))⁻¹ *
    gauge (tier m l t) (q (entry m l t s.b)) = _
  rw [gauge_q (top s.a s.pos),gauge_q (top s.b s.pos),right_rank s.a s.pos,
    left_rank h₀ s.b (neg_lt_zero.mpr s.pos),positive.one,inv_one,one_mul]

theorem south (h₀ : l+t ≤ m) :
    (atlas m).T (s.south.map (image_cont m l t)) = positive (mirror h₀) := by
  have h := neg_lt_zero.mpr s.pos
  rw [Charts.in_chart _ _ (tier m l t)
    (fun u => down' (mirror h₀) (bottom h₀ (s.south u) h)),Charts.val]
  change (gauge (tier m l t) (q (entry m l t s.c)))⁻¹ *
    gauge (tier m l t) (q (entry m l t s.d)) = _
  rw [reindexed _ (bottom h₀ s.c h),reindexed _ (bottom h₀ s.d h),
    left_rank h₀ s.c h,right_rank s.d s.pos,inv_mul_cancel,mirror_inv,mul_one,
    positive.one,inv_one,one_mul]

theorem trace (h₀ : l+t ≤ m) :
    (atlas m).T (s.square.map (image_cont m l t)) = twist m l t := by
  have west : (atlas m).T (s.west.map (image_cont m l t)) = 1 :=
    clear_path _ (fun u => down' (mirror h₀) (left h₀ (s.west u) (neg_lt_zero.mpr s.pos)))
  have east : (atlas m).T (s.east.map (image_cont m l t)) = 1 :=
    clear_path _ (fun u => down (right (s.east u) s.pos))
  rw [Scale.square,Path.map_trans,Path.map_trans,Path.map_trans,
    Charts.read_trans,Charts.read_trans,Charts.read_trans,north s h₀,west,south s h₀,east,
    mul_one,half_square h₀]

end PointCollisions
end LeanK6.PeriodMaps.Sphere.Geo
