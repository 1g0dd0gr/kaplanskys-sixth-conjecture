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

public import LeanK6.Rigidity.MotionOfMarks.MotionEdges

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6900
set_option synthInstance.maxHeartbeats 180000

namespace LeanK6.PeriodMaps.Sphere.Geo
open Filter Set Metric Topology
open scoped Classical OnePoint BigOperators Topology unitInterval
open LeanK6.PeriodMaps.Atlas PathClasses
open LeanK6.ColoredSpheres.Braid DiskBraids
open ColoredDisk ColoredDisk.FramedLifts
open Rotate Cluster

namespace Cluster.ExpansionData

namespace Annular

def profile (R d : ℝ) := max 0 (min 1 (2-2*d/R))

theorem inside {R d : ℝ} (h : 0 < R) (e : d ≤ R/2) : profile R d = 1 := by
  have u : 2*d/R ≤ 1 := (div_le_iff₀ h).mpr (by linarith)
  rw [profile,min_eq_left (by linarith),max_eq_right zero_le_one]

theorem outside {R d : ℝ} (h : 0 < R) (e : R ≤ d) : profile R d = 0 := by
  have u : 2 ≤ 2*d/R := (le_div_iff₀ h).mpr (by linarith)
  rw [profile,max_eq_left ((min_le_right _ _).trans (by linarith))]

def polar (c : ℂ) (R t : ℝ) (x : ℂ) :=
  Circle.exp (2 * Real.pi * t * profile R (dist x c))

def turn (c : ℂ) (R t : ℝ) (x : ℂ) :=
  c + (polar c R t x : ℂ) * (x-c)

variable (c : ℂ) (R : ℝ)

theorem continuous_turn : Continuous (fun u : ℝ × ℂ => turn c R u.1 u.2) := by
  unfold turn polar profile
  fun_prop

theorem dist_turn (t : ℝ) (x : ℂ) : dist (turn c R t x) c = dist x c := by
  rw [dist_eq_norm,turn,add_sub_cancel_left,norm_mul,Circle.norm_coe,one_mul,dist_eq_norm]

theorem turn_zero (x : ℂ) : turn c R 0 x = x := by simp [turn,polar]

theorem turn_add (s t : ℝ) (x : ℂ) :
    turn c R s (turn c R t x) = turn c R (s+t) x := by
  have h : polar c R s (turn c R t x) = polar c R s x := by rw [polar,dist_turn,polar]
  have e : polar c R (s+t) x = polar c R s x * polar c R t x := by
    rw [polar,mul_add,add_mul,Circle.exp_add]
    rfl
  rw [turn,h,turn,add_sub_cancel_left,turn,e,Circle.coe_mul,mul_assoc]

def homeo (t : ℝ) : ℂ ≃ₜ ℂ where
  toFun := turn c R t
  invFun := turn c R (-t)
  left_inv x := by rw [turn_add,neg_add_cancel,turn_zero]
  right_inv x := by rw [turn_add,add_neg_cancel,turn_zero]
  continuous_toFun := (continuous_turn c R).comp (continuous_const.prodMk continuous_id)
  continuous_invFun := (continuous_turn c R).comp (continuous_const.prodMk continuous_id)

def band : Set ℂ := {x | R/2 ≤ dist x c ∧ dist x c ≤ R}

variable {c R} {x : ℂ} (h : 0 < R)
include h

theorem homeo_inside (d : dist x c ≤ R/2) (t : I) :
    homeo c R t.val x = c + (positiveCircle t : ℂ) * (x-c) := by
  change turn c R _ _ = _
  rw [turn,polar,inside h d,mul_one]
  rfl

theorem homeo_outside (d : R ≤ dist x c) (t : ℝ) : homeo c R t x = x := by
  change turn c R _ _ = _
  rw [turn,polar,outside h d]
  simp

theorem supported (d : x ∉ band c R) : homeo c R 1 x = x := by
  by_cases j : R ≤ dist x c
  · exact homeo_outside h j 1
  have e : dist x c ≤ R/2 := le_of_not_ge (fun u => d ⟨u,le_of_not_ge j⟩)
  change homeo c R (1 : I).val x = _
  rw [homeo_inside h e]
  simp

theorem derivative_inside (d : dist x c < R/2) (t : I) :
    HasDerivAt (homeo c R t.val) (positiveCircle t : ℂ) x := by
  have g : HasDerivAt (fun y : ℂ => c + (positiveCircle t : ℂ) * (y-c))
      (positiveCircle t : ℂ) x := by
    simpa only [mul_one] using!
      ((((hasDerivAt_id' x).sub_const c).const_mul (positiveCircle t : ℂ)).const_add c)
  apply g.congr_of_eventuallyEq
  filter_upwards [isOpen_ball.mem_nhds (mem_ball.mpr d)] with y u using
    homeo_inside h (mem_ball.mp u).le t

theorem derivative_outside (d : R < dist x c) (t : I) :
    HasDerivAt (homeo c R t.val) 1 x := by
  apply (hasDerivAt_id' x).congr_of_eventuallyEq
  filter_upwards [(continuousAt_id.dist continuousAt_const).eventually (lt_mem_nhds d)]
    with y u using homeo_outside h (le_of_lt u) t.val

end Annular

end Cluster.ExpansionData

end LeanK6.PeriodMaps.Sphere.Geo
end
