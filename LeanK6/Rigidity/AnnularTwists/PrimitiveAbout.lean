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

public import LeanK6.Rigidity.AnnularTwists.Square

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

namespace Index

def about (f : I → ℂ) (p : TwoSphere) : ℤ :=
  p.elim 0 (fun z => ind (fun t => f t - z))

variable {f : I → ℂ} (hf : Continuous f) (e : f 0 = f 1)

include hf e

theorem about_far {z : ℂ} (hz : ∀ t, ‖f t‖ < ‖z‖) : about f ↑z = 0 := by
  refine Eq.trans ?_ (const (-z))
  symm
  apply hom (F:=fun u => u.1.val • f u.2 - z)
  · refine ⟨((continuous_subtypeVal.comp continuous_fst).smul
      (hf.comp continuous_snd)).sub continuous_const,fun u => sub_ne_zero.mpr ?_⟩
    apply ne_of_apply_ne (fun w : ℂ => ‖w‖)
    rw [norm_smul,Real.norm_of_nonneg u.1.property.1]
    exact ((mul_le_of_le_one_left (norm_nonneg _) u.1.property.2).trans_lt (hz _)).ne
  · intro s
    rw [e]
  · intro t
    rw [show (0:I).val = 0 from rfl,zero_smul,zero_sub]
  intro t
  rw [show (1:I).val = 1 from rfl,one_smul]

theorem about_ball {x z : ℂ} {r : ℝ} (hr : 0 < r) (hz : z ∈ ball x r)
    (h : ball x r ⊆ (range f)ᶜ) : about f ↑z = about f ↑x := by
  let c (s : I) := (1-s.val) • z + s.val • x
  have hc : Continuous c := ((continuous_const.sub continuous_subtypeVal).smul
    continuous_const).add (continuous_subtypeVal.smul continuous_const)
  have k (s : I) : c s ∈ ball x r :=
    convex_ball x r hz (mem_ball_self hr) (sub_nonneg.mpr s.property.2) s.property.1 (sub_add_cancel _ _)
  apply hom (F:=fun u => f u.2 - c u.1)
  · exact ⟨(hf.comp continuous_snd).sub (hc.comp continuous_fst),
      fun u => sub_ne_zero.mpr (fun eq => h (k u.1) ⟨_,eq⟩)⟩
  · intro s
    rw [e]
  · intro t
    unfold c
    rw [show (0:I).val = 0 from rfl,sub_zero,zero_smul,one_smul,add_zero]
  intro t
  unfold c
  rw [show (1:I).val = 1 from rfl,sub_self,zero_smul,one_smul,zero_add]

theorem about_continuousAt {p : TwoSphere} (hp : ∀ t, (f t : TwoSphere) ≠ p) :
    ContinuousAt (about f) p := by
  apply (continuousAt_const (y:=about f p)).congr_of_eventuallyEq
  cases p using OnePoint.rec with
  | infty =>
    obtain ⟨R,hR⟩ := (isCompact_range hf).isBounded.subset_ball 0
    filter_upwards [(exterior_open R).mem_nhds (exterior_infty R)] with z hz
    cases z using OnePoint.rec with
    | infty => rfl
    | coe z => exact about_far hf e (fun t =>
        (mem_ball_zero_iff.mp (hR (mem_range_self t))).trans ((exterior_finite _ _).mp hz))
  | coe p =>
    have hn : p ∈ (range f)ᶜ := by
      rintro ⟨t,rfl⟩
      exact hp t rfl
    obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp
      ((isCompact_range hf).isClosed.isOpen_compl.mem_nhds hn)
    filter_upwards [(OnePoint.isOpenMap_coe _ isOpen_ball).mem_nhds
      (mem_image_of_mem _ (mem_ball_self hr))]
    rintro _ ⟨z,hz,rfl⟩
    exact about_ball hf e hr hz h

end Index

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
end
