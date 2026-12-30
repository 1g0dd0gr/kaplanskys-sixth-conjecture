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

open LeanK6.PeriodMaps.Atlas
open LeanK6.ColoredSpheres.Braid DiskBraids DiskBraids.Cable
open Rotate Latitude
open Punctures

namespace Index

variable {x y : Needle}

theorem power {p q : Path x x} {j : ℤ}
    (e : PathClasses.loop p = PathClasses.loop q ^ j) :
    over p = j * over q := by
  have h := congrArg (charts.holonomy x) e
  rw [map_zpow,Charts.holonomy_loop,Charts.holonomy_loop] at h
  unfold over
  rw [h]
  change (Multiplicative.ofAdd ((charts.T q)⁻¹).toAdd ^ j).toAdd = _
  rw [← ofAdd_zsmul,zsmul_eq_mul]
  rfl

theorem exponent (p : Path one.upper one.upper) :
    PathClasses.loop p = rotation ^ over p := by
  apply degree.injective
  rw [map_zpow,degree_rotation,← ofAdd_zsmul,zsmul_one,loop]
  rfl

def weight (F : C(Needle,Needle)) : ℤ :=
  over (Block.ringPath.map F.continuous)

theorem times_at (F : C(Needle,Needle)) (p : Path one.upper one.upper) :
    over (p.map F.continuous) = over p * weight F := by
  have h := congrArg (Geo.push F.continuous one.upper) (exponent p)
  rw [map_zpow,rotation_door,Geo.push_loop,Geo.push_loop] at h
  exact power h

theorem times (F : C(Needle,Needle)) (p : Path x x) :
    over (p.map F.continuous) = over p * weight F := by
  obtain ⟨u⟩ := stem x
  have e := times_at F ((u.trans p).trans u.symm)
  rw [Path.map_trans,Path.map_trans,← Path.map_symm,trans,trans,symm,trans,trans,symm,
    add_right_comm _ (over (p.map _)),add_neg_cancel,zero_add,
    add_right_comm _ (over p),add_neg_cancel,zero_add] at e
  exact e

theorem loop_of {f : I → ℂ} (hf : Good f) (e : f 0 = f 1) :
    ∃ (x : Needle) (p : Path x x), ∀ t, (p t).val = f t :=
  ⟨_,(path hf).cast rfl (Subtype.ext e),fun _ => rfl⟩

theorem times_val (F : C(Needle,Needle)) {f g : I → ℂ} (hf : Good f) (e : f 0 = f 1)
    (k : ∀ t, (F ⟨f t,hf.2 t⟩).val = g t) : ind g = ind f * weight F := by
  obtain ⟨x,p,hp⟩ := loop_of hf e
  have u : (fun t => ((p.map F.continuous) t).val) = g := by
    funext t
    exact (congrArg (fun w => (F w).val) (show p t = ⟨f t,hf.2 t⟩ from
      Subtype.ext (hp t))).trans (k t)
  rw [← u,ind_path,times,← funext hp,ind_path]

theorem unit_of {F : C(Needle,Needle)} {f g : I → ℂ} (hf : Good f)
    (e : f 0 = f 1) (k : ∀ t, (F ⟨f t,hf.2 t⟩).val = g t)
    (h : ind g = 1) : weight F = 1 ∨ weight F = -1 := by
  have u := (times_val F hf e k).symm.trans h
  exact Int.isUnit_iff.mp (IsUnit.of_mul_eq_one_right _ u)

end Index

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
end
