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

public import LeanK6.Rigidity.AnnularTwists.FrameLoop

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

open CompactDiffeo Centered Rotate

variable {U : Set TwoSphere} {F : Ambient} {G : ℂ → ℂ} {m : ℕ} {x : Ordered m}

theorem Fixed.pushed (f : Fixed U G) (hx : Clear U x) (hF : F ∞ = ∞)
    (e : ∀ z : ℂ, (G z : TwoSphere) = F z) : Pushed F (f.trail hx) := by
  obtain ⟨L,hL,near⟩ := Centered.prescribe x (F:=f.regular.alexander)
    (f.locally_centered hx) (fun _ _ => 0) (fun _ => continuous_const) (fun _ => rfl)
    (fun i => ⟨1,f.end_germ hx i⟩)
  have st : L.sphere 0 = 1 := Punctured.sphere_static L
    (fun z => (hL 0 (Or.inl rfl) z).trans (congrFun (shrink_start G) z))
  have en : L.sphere 1 = F := by
    apply Homeomorph.ext
    intro p
    cases p using OnePoint.rec with
    | infty => exact hF.symm
    | coe z =>
      rw [PlaneFamily.sphere_finite,hL 1 (Or.inr rfl)]
      change (shrink G 1 z : TwoSphere) = F z
      rw [shrink_finish,e]
  refine ⟨L.sphere,st,en,L.continuous_sphere,fun i s => ?_⟩
  have ht : Tendsto (fun u : I × ℂ => (u.1,u.2-center x i)) (𝓝 (s,center x i)) (𝓝 (s,0)) := by
    have c : Continuous (fun u : I × ℂ => (u.1,u.2-center x i)) :=
      continuous_fst.prodMk (continuous_snd.sub continuous_const)
    simpa only [sub_self] using! (c.continuousAt (x:=(s,center x i))).tendsto
  filter_upwards [ht.eventually (near i s)] with u hu
  change L.move u.1 (center x i + (u.2-center x i)) = shrink G u.1 (center x i) +
    fractional (f.angle x u.1 i) 0 (u.2-center x i) at hu
  rw [add_sub_cancel,fractional,zero_mul,add_zero,div_one] at hu
  rw [PlaneFamily.sphere_finite,germ,f.step,hu]
  rfl

theorem Fixed.read_loop (f : Fixed U G) (hx : Clear U x) :
    readOrdered ((f.trail hx).map continuous_fst) =
      readOrdered (f.loop x.1 (fun i => f.fixed _ (hx.mem i))) :=
  read_same _ _ (fun _ => rfl)

theorem Fixed.read_positions {a b Q : ℝ} (f : Fixed U G) (o : Outside U F)
    (h : Zone U a b) (D : Distortion G Q) (hx : Sides x U) (c : Clear U x) :
    ∃ (z : Cell (regions (inner U x) 0 a)) (p : Path x.1 z.val) (j : ℤ),
      Atlas.PathClasses.loop (D.common f h) = (Atlas.PathClasses.loop positiveCircle)^j ∧
      readOrdered ((f.trail c).map continuous_fst) =
        readOrdered p * (readOrdered (rigid (inner U x) 0 z)) ^ j * (readOrdered p)⁻¹ := by
  obtain ⟨r,hr⟩ := exists_scale (inner U x) h.positive (h.positive.trans_le h.le) D.gt
  obtain ⟨p,hp⟩ := h.path o hx hr D.gt
  obtain ⟨j,e,hj⟩ := hr.read_spin D f h
  refine ⟨hr.atCell D.gt h.le,p,j,e,?_⟩
  rw [f.read_loop c,f.relocate p hp _ (hr.fixed f h),hj]

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
end
