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

public import LeanK6.Rigidity.AnnularTwists.Slide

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

def ring (q : ℂ → ℂ) (v : Circle) := q ((v:ℂ) * (3/2))

theorem radius_cont : Continuous radius := by unfold radius blend; fun_prop

theorem axis_ring_cont (c : Primitive.Coordinates A T q) : Continuous (ring q) := by
  have h (v : Circle) : (v : ℂ) * (3/2) ∈ middle := by
    convert band_mem v (by norm_num : (3/2:ℝ) ∈ Icc 1 2) using 2
    norm_num
  exact c.continuous.comp_continuous (continuous_subtypeVal.mul continuous_const) h

theorem axis_ring_ne (c : Primitive.Coordinates A T q) (hL : T A.left = ((0:ℂ):TwoSphere))
    (v : Circle) : ring q v ≠ 0 := by
  apply c.nonzero hL
  convert band_mem v (by norm_num : (3/2:ℝ) ∈ Icc 1 2) using 2
  norm_num

theorem deform (c : Primitive.Coordinates A T q) (hL : T A.left = ((0:ℂ):TwoSphere))
    {v : I → Circle} (hv : Continuous v) (h₀ : v 0 = 1) (h₁ : v 1 = 1) :
    Index.ind (fun t => q ((v t:ℂ)*radius t)) =
      Index.ind (fun t => q (radius t)) + Index.ind (fun t => ring q (v t)) := by
  let R (z : I × I) := blend z.1 (radius z.2) (3/2)
  have r (z : I × I) : R z ∈ Icc (1:ℝ) 2 := blend_closed _ (radius_mem _) (by norm_num)
  have rc : Continuous R := by unfold R radius blend; fun_prop
  let B (z : I × I) := q ((v z.2 : ℂ) * R z)
  have hv' := (continuous_subtypeVal.comp hv).comp (continuous_snd (X:=I))
  have h : Index.ClearBox B := ⟨c.continuous.comp_continuous
    (hv'.mul (Complex.continuous_ofReal.comp rc)) (fun z => band_mem _ (r z)),
    fun z => c.nonzero hL (band_mem _ (r z))⟩
  have k : Index.ClearBox (fun z => q (R z)) := ⟨c.continuous.comp_continuous
    (Complex.continuous_ofReal.comp rc) (fun z => Collar.band_middle (interval (r z))),
    fun z => c.nonzero hL (Collar.band_middle (interval (r z)))⟩
  have h' := Index.square h
  have k' := Index.square k
  simp only [B,R,h₀,h₁,Circle.coe_one,one_mul,blend_left,blend_right,
    Complex.ofReal_div,Complex.ofReal_ofNat] at h' k'
  rw [Index.const] at k'
  unfold ring
  omega

end Polar

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
end
