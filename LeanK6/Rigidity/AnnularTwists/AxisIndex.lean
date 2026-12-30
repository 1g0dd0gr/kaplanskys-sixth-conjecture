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

public import LeanK6.Rigidity.AnnularTwists.Limits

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

def turn (G : ℂ → ℂ) (w : ℂ) : ℤ := Index.ind (fun t => shrink G t w)

theorem turn_slide (f : Fixed U G) (D : Distortion G Q)
    {p : I → ℂ} (hp : Index.Good p) :
    turn G (p 0) + Index.ind (fun s => G (p s)) = Index.ind p + turn G (p 1) := by
  let B (z : I × I) := shrink G z.2 (p z.1)
  have h : Index.ClearBox B := by
    refine ⟨f.regular.shrink_continuous.comp (continuous_snd.prodMk (hp.1.comp continuous_fst)),
      fun z e => hp.2 z.1 ((f.regular.shrink_bijective z.2).injective ?_)⟩
    exact e.trans (Secant.origin D _).symm
  have k := Index.square h
  simp only [B,shrink_start,shrink_finish,id_eq] at k
  exact k

theorem axis_good (c : Primitive.Coordinates A T q) (hL : T A.left = ((0:ℂ):TwoSphere))
    {r s : ℝ} (hrs : r ≤ s) (hr : 1/2 < r) (hs : s < 4) :
    Index.Good (fun t => q (blend t r s)) := by
  have b (t : I) : (↑(blend t r s) : ℂ) ∈ middle := by
    have h := blend_closed t (left_mem_Icc.mpr hrs) (right_mem_Icc.mpr hrs)
    exact ofReal ⟨hr.trans_le h.1,h.2.trans_lt hs⟩
  exact ⟨c.continuous.comp_continuous (by unfold blend; fun_prop) b,fun t => c.nonzero hL (b t)⟩

theorem axis_agree (f : Fixed U G) (D : Distortion G Q)
    (c : Primitive.Coordinates A T q) (hL : T A.left = ((0:ℂ):TwoSphere))
    {r s : ℝ} (hrs : r ≤ s) (hr : 1/2 < r) (hs : s < 4)
    (fix : ∀ z ∈ Icc r s, G (q z) = q z) : turn G (q r) = turn G (q s) := by
  have e := turn_slide f D (axis_good c hL hrs hr hs)
  have k (t : I) := fix _ (blend_closed t (left_mem_Icc.mpr hrs) (right_mem_Icc.mpr hrs))
  rw [funext k,blend_left,blend_right,add_comm] at e
  exact add_left_cancel e

theorem inside_index (f : Fixed U G) (h : Zone U a b) (D : Distortion G Q)
    (op : IsOpen U) (o : ((0:ℂ):TwoSphere) ∈ U) {z : ℂ} (nz : z ≠ 0) (hz : ‖z‖ < a) :
    turn G z = turn G ((a/2:ℝ):ℂ) := by
  have e := Secant.inner_value f h D op o nz (h.near _ hz) (mem_connectedComponentIn o)
  simp only [Secant.winding,alexander,Secant.origin D,sub_zero] at e
  exact e

theorem outside_index (f : Fixed U G) (h : Zone U a b)
    {z : ℂ} (hz : b ≤ ‖z‖) : turn G z = 0 := by
  rw [turn,funext (fun t => f.outside h t z hz),Index.const]

end Polar

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
end
