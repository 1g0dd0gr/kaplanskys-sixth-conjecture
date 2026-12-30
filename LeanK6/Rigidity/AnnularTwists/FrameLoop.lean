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

public import LeanK6.Rigidity.AnnularTwists.Restriction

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

open CompactDiffeo Centered

variable {U : Set TwoSphere} {G : ℂ → ℂ} {m : ℕ} {x : Ordered m}

structure Clear (U : Set TwoSphere) (x : Ordered m) : Prop where
  openSet : IsOpen U
  mem : ∀ i, (center x i : TwoSphere) ∈ U
  nonzero : ∀ i, center x i ≠ 0

namespace Fixed

variable (f : Fixed U G) (hx : Clear U x)

include hx in
theorem locally_centered (i : Fin m) : Centered (difference f.regular.alexander (center x i)) :=
  f.regular.centered (hx.nonzero i)

include hx in
theorem end_germ (i : Fin m) :
    ∀ᶠ d in 𝓝 (0:ℂ), difference f.regular.alexander (center x i) 1 d = fractional 1 0 d := by
  have h : Continuous (fun d : ℂ => (↑(center x i + d) : TwoSphere)) :=
    OnePoint.continuous_coe.comp (continuous_const.add continuous_id)
  have h0 : (↑(center x i + (0:ℂ)) : TwoSphere) ∈ U := by rw [add_zero];exact hx.mem _
  filter_upwards [(hx.openSet.preimage h).mem_nhds
    (show (0:ℂ) ∈ (fun d : ℂ => (↑(center x i + d) : TwoSphere)) ⁻¹' U from h0)] with d hd
  change shrink G 1 (center x i+d) - shrink G 1 (center x i) = _
  rw [shrink_finish,f.fixed _ hd,f.fixed _ (hx.mem i),add_sub_cancel_left]
  simp [fractional]

def angle (x : Ordered m) (t : I) (i : Fin m) : ℂ :=
  coeff (difference f.regular.alexander (center x i)) t

def needleAt (hx : Clear U x) (t : I) (i : Fin m) : Latitude.Needle :=
  ⟨f.angle (x:=x) t i * tangent x i,mul_ne_zero ((f.locally_centered hx i).coeff_ne t) (tangent_ne x i)⟩

def trail (hx : Clear U x) : Path x x where
  toFun t := (f.move t x.1, f.needleAt hx t)
  continuous_toFun := (f.continuous_move.comp (continuous_id.prodMk continuous_const)).prodMk
    (continuous_pi fun i => (((f.locally_centered hx i).coeff_cont).mul continuous_const).subtype_mk _)
  source' := Prod.ext (f.move_start x.1) (funext fun i => Subtype.ext (by
    change coeff (difference f.regular.alexander (center x i)) 0 * tangent x i = tangent x i
    rw [(f.locally_centered hx i).coeff_start,one_mul]))
  target' := Prod.ext (f.move_end x.1 (fun i => f.fixed _ (hx.mem i))) (funext fun i =>
    Subtype.ext (by
      change coeff (difference f.regular.alexander (center x i)) 1 * tangent x i = tangent x i
      rw [coeff_of_fractional (f.end_germ hx i),one_mul]))

theorem step (s : I) (i : Fin m) :
    tangent (f.trail hx s) i / tangent x i = f.angle (x:=x) s i :=
  mul_div_cancel_right₀ _ (tangent_ne x i)

end Fixed

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
end
