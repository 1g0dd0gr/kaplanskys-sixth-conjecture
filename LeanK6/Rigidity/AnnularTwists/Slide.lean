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

public import LeanK6.Rigidity.AnnularTwists.Action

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
open LeanK6.ColoredSpheres.Braid DiskBraids DiskBraids.Cable
open Rotate Latitude
open CompactDiffeo

namespace Polar

variable {A : Collar} {T F : Ambient} {q G : ℂ → ℂ} {a b Q : ℝ} {U : Set TwoSphere}
variable {χ : ℝ → ℝ}

theorem Action.inner (k : Action G q χ) (c : Primitive.Coordinates A T q)
    (hL : T A.left = ((0:ℂ):TwoSphere))
    (f : Fixed U G) (h : Zone U a b) (D : Distortion G Q)
    (op : IsOpen U) (o : ((0:ℂ):TwoSphere) ∈ U) :
    turn G (q (1:ℝ)) = turn G ((a/2:ℝ):ℂ) := by
  obtain ⟨r,hr,le⟩ := axis_near c hL h.positive
  have hz := c.nonzero hL (ofReal ⟨hr.1,hr.2.trans (by norm_num)⟩)
  refine Eq.trans (axis_agree f D c hL hr.2.le hr.1 (by norm_num) ?_).symm
    (inside_index f h D op o hz le)
  intro z hz
  rcases hz.2.eq_or_lt with e|e
  · subst z
    rw [k.rotate _ (by norm_num),k.one,Circle.coe_one,one_mul]
  exact k.away z ⟨hr.1.trans_le hz.1,e.trans (by norm_num)⟩ (.inl e)

theorem Action.outer (k : Action G q χ) (c : Primitive.Coordinates A T q)
    (hL : T A.left = ((0:ℂ):TwoSphere)) (hR : T A.right = ∞)
    (f : Fixed U G) (h : Zone U a b) (D : Distortion G Q) :
    turn G (q (2:ℝ)) = 0 := by
  obtain ⟨r,hr,le⟩ := axis_far c hR b
  refine (axis_agree f D c hL hr.1.le (by norm_num) hr.2 ?_).trans
    (outside_index f h le.le)
  intro z hz
  rcases hz.1.eq_or_lt with e|e
  · subst z
    rw [k.rotate _ (by norm_num),k.two,Circle.coe_one,one_mul]
  exact k.away z ⟨lt_trans (by norm_num) e,hz.2.trans_lt hr.2⟩ (.inr e)

def radius (t : I) : ℝ := blend t 1 2

theorem radius_mem (t : I) : radius t ∈ Icc (1:ℝ) 2 :=
  blend_closed t (by norm_num) (by norm_num)

theorem Action.difference (k : Action G q χ) (c : Primitive.Coordinates A T q)
    (hL : T A.left = ((0:ℂ):TwoSphere)) (hR : T A.right = ∞)
    (f : Fixed U G) (h : Zone U a b) (D : Distortion G Q)
    (op : IsOpen U) (o : ((0:ℂ):TwoSphere) ∈ U) :
    turn G ((a/2:ℝ):ℂ) + Index.ind (fun t => q ((Circle.exp (χ (radius t)) : ℂ) * radius t)) =
      Index.ind (fun t => q (radius t)) := by
  have e := turn_slide f D (axis_good c hL (by norm_num : (1:ℝ) ≤ 2) (by norm_num) (by norm_num))
  rw [blend_left,blend_right,k.inner c hL f h D op o,k.outer c hL hR f h D,add_zero] at e
  exact (congrArg (fun w => turn G ((a/2:ℝ):ℂ) + Index.ind w)
    (funext fun t => (k.rotate _ (radius_mem t)).symm)).trans e

end Polar

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
end
