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

public import LeanK6.Rigidity.AnnularTwists.Tracks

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

open CompactDiffeo

variable {U : Set TwoSphere} {a b Q : ℝ} {G : ℂ → ℂ} {m : ℕ}
    {S : Finset (Fin m)} {r : Fin m → ℝ}

namespace Scale

variable (hr : Scale S a b Q r) (D : Distortion G Q) (h : Zone U a b)

theorem origin_edge (s : I) : hr.track D h.positive s 0 = hr.conf D.gt := by
  apply Subtype.ext
  funext i
  change hr.strand D h.positive s 0 i = (r i : ℂ)
  rw [strand,D.phase_zero,Circle.coe_one,mul_one,amplitude,radial,shrink_start,id_eq,
    Complex.norm_real,Real.norm_of_nonneg (hr.pos i).le,blend_same]

theorem terminal_edge (f : Fixed U G) (s : I) :
    hr.track D h.positive s 1 = hr.conf D.gt := by
  apply Subtype.ext
  funext i
  change hr.strand D h.positive s 1 i = (r i : ℂ)
  rw [strand,D.phase_finish _ (hr.blend_fixed f h s i),Circle.coe_one,mul_one,
    amplitude,radial,shrink_finish,hr.fixed f h,Complex.norm_real,
    Real.norm_of_nonneg (hr.pos i).le,blend_same]

theorem phase_congr {x y : ℝ} {hx : 0 < x} {hy : 0 < y} (e : x = y) (t : I) :
    D.phase hx t = D.phase hy t := by
  subst y
  rfl

theorem start_edge (t : I) (i : Fin m) :
    (hr.track D h.positive 0 t).val i = shrink G t (hr.conf D.gt |>.val i) := by
  change hr.strand D h.positive 0 t i = radial G t (r i)
  rw [strand,amplitude,blend_left]
  refine Eq.trans ?_ (D.phase_mul (hr.pos i) t)
  congr 2
  exact phase_congr D (blend_left _ _) t

def atCell (hq : 1 < Q) (hab : a ≤ b) : Rotate.Cell (Rotate.regions S 0 a) :=
  ⟨_,hr.regions hq hab⟩

theorem finish_edge (f : Fixed U G) (t : I) :
    hr.track D h.positive 1 t = Rotate.rotated S 0 (D.common f h t) (hr.atCell D.gt h.le) := by
  apply Subtype.ext
  funext i
  change hr.strand D h.positive 1 t i =
    Rotate.coordinate S 0 (D.common f h t) (hr.conf D.gt) i
  rw [strand,amplitude,blend_right,Rotate.coordinate]
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi,zero_add,sub_zero,mul_comm]
    change (_ : ℂ) * (r i : ℂ) = (D.phase (half_pos h.positive) t : ℂ) * (r i : ℂ)
    congr 2
    apply phase_congr D
    rw [blend_right,aim,ite_eq_left hi]
  rw [ite_eq_right hi,D.phase_far f h _ (by
    rw [blend_right,aim,ite_eq_right hi]
    exact (hr.outside i hi).le),Circle.coe_one,mul_one]
  rfl

end Scale

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
end
