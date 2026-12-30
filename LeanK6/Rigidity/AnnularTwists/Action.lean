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

public import LeanK6.Rigidity.AnnularTwists.AxisIndex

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

structure Profile (χ : ℝ → ℝ) : Prop where
  cont : ContinuousOn χ (Icc 1 2)
  begin : χ 1 = 2 * Real.pi ∨ χ 1 = -(2 * Real.pi)
  finish : χ 2 = 0

theorem Profile.one {χ : ℝ → ℝ} (p : Profile χ) : Circle.exp (χ 1) = 1 := by
  rcases p.begin with h|h
  · rw [h,Circle.exp_two_pi]
  rw [h,Circle.exp_neg,Circle.exp_two_pi,inv_one]

theorem Profile.two {χ : ℝ → ℝ} (p : Profile χ) : Circle.exp (χ 2) = 1 := by
  rw [p.finish,Circle.exp_zero]

theorem band_mem (u : Circle) {r : ℝ} (hr : r ∈ Icc (1:ℝ) 2) :
    (u : ℂ) * r ∈ middle := by
  have h := Collar.band_middle (interval hr)
  rw [middle,mem_ofPred_eq,norm_mul,Circle.norm_coe,one_mul]
  exact h

structure Action (G q : ℂ → ℂ) (χ : ℝ → ℝ) : Prop extends Profile χ where
  rotate : ∀ r ∈ Icc (1:ℝ) 2, G (q r) = q ((Circle.exp (χ r) : ℂ) * r)
  away : ∀ r ∈ Ioo (1/2:ℝ) 4, (r < 1 ∨ 2 < r) → G (q r) = q r

theorem action (hf : A.Dehn F) (c : Primitive.Coordinates A T q)
    (o : Outside U (T*F*T⁻¹)) : ∃ χ, Action o.plane q χ := by
  obtain ⟨h,χ,hh,h₁,h₂,e⟩ := hf
  have g (z : ℂ) (hz : z ∈ middle) :
      (o.plane (q z) : TwoSphere) = T (F (A.point z)) := by
    rw [Outside.plane,finitePart_eq,c _ hz]
    change T (F (T.symm (T _))) = _
    rw [T.symm_apply_apply]
  refine ⟨χ,⟨hh,h₁,h₂⟩,fun r hr => ?_,fun r hr hn => ?_⟩
  · apply OnePoint.coe_injective
    rw [g _ (Collar.band_middle (interval hr)),c _ (band_mem _ hr),e _ (interval hr),
      Complex.norm_real,Real.norm_of_nonneg (le_trans (by norm_num) hr.1)]
  have k : (r:ℂ) ∉ band := by
    have v : 0 ≤ r := le_trans (by norm_num) hr.1.le
    simp only [band,mem_ofPred_eq,Complex.norm_real,Real.norm_of_nonneg v]
    rintro ⟨x,y⟩
    exact hn.elim (not_lt_of_ge y) (not_lt_of_ge x)
  apply OnePoint.coe_injective
  rw [g _ (ofReal hr),h _ (A.clear (Collar.middle_shell (ofReal hr)) k),c _ (ofReal hr)]

end Polar

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
end
