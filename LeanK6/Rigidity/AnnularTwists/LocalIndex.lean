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

public import LeanK6.Rigidity.AnnularTwists.MapIndex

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
open Punctures

namespace Index

theorem circle_good (p : I → Circle) (h : Continuous p) :
    Good (fun t => (p t : ℂ)) :=
  ⟨continuous_subtypeVal.comp h,fun _ => Circle.coe_ne_zero _⟩

theorem positive : ind (fun t => (positiveCircle t : ℂ)) = 1 := by
  rw [← scale Complex.I_ne_zero (circle_good positiveCircle positiveCircle.continuous)
    (by rw [positiveCircle.source,positiveCircle.target])]
  have e : (fun t => Complex.I * (positiveCircle t : ℂ)) = fun t => (expAtI t).val := by
    funext t
    change Complex.I * (Circle.exp _ : ℂ) = _
    rw [Circle.coe_exp]
    rfl
  rw [e,ind_path,loop,PathClasses.hom expAtI_positive.some,←loop,ring_ind]

theorem local_unit (F : C(Needle,Needle)) {V : Set ℂ} (hv : V ∈ 𝓝 (0:ℂ))
    (s : ℂ → ℂ) (hc : ContinuousOn s V)
    (h : ∀ z ∈ V, z ≠ 0 → ∃ e : s z ≠ 0, (F ⟨s z,e⟩).val = z) :
    weight F = 1 ∨ weight F = -1 := by
  obtain ⟨δ,hδ,hs⟩ := Metric.mem_nhds_iff.mp hv
  let g (t : I) := ((δ/2:ℝ):ℂ) * (positiveCircle t : ℂ)
  have a (t : I) : g t ∈ V := by
    apply hs
    unfold g
    rw [mem_ball_zero_iff,norm_mul,Circle.norm_coe,mul_one,Complex.norm_real,
      Real.norm_of_nonneg (half_pos hδ).le]
    exact half_lt_self hδ
  have b (t : I) : g t ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (half_pos hδ).ne') (Circle.coe_ne_zero _)
  have good : Good (fun t => s (g t)) :=
    ⟨hc.comp_continuous (continuous_const.mul (circle_good _ positiveCircle.continuous).1) a,
      fun t => (h _ (a t) (b t)).choose⟩
  apply unit_of (F:=F) (g:=g) good
  · simp only [g,positiveCircle.source,positiveCircle.target]
  · intro t
    exact (h _ (a t) (b t)).choose_spec
  unfold g
  rw [scale (Complex.ofReal_ne_zero.mpr (half_pos hδ).ne')
    (circle_good _ positiveCircle.continuous) (by rw [positiveCircle.source,positiveCircle.target]),positive]

end Index

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
end
