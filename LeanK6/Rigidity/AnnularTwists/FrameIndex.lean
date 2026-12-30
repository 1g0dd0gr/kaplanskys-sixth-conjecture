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

public import LeanK6.Rigidity.AnnularTwists.Rotation
public import LeanK6.Rigidity.AnnularTwists.LocalIndex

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

variable {m : ℕ}

def countFrame {x y : Ordered m} (p : Path x y) (i : Fin m) :=
  Index.ind (fun t => ((p t).2 i).val)

theorem countFrame_eq {x y : Ordered m} (p : Path x y) (i : Fin m) :
    countFrame p i = Index.over (p.map ((continuous_apply i).comp continuous_snd)) := by
  rw [← Index.ind_path]
  rfl

theorem countFrame_return {x y : Ordered m} (p : Path x y) (b : Path y y) (i : Fin m) :
    countFrame ((p.trans b).trans p.symm) i = countFrame b i := by
  rw [countFrame_eq,countFrame_eq,Path.map_trans,Path.map_trans,← Path.map_symm,
    Index.trans,Index.trans,Index.symm]
  omega

theorem frame_group {p : Path (startPoint m) (startPoint m)} (z : Torus.Wind (Fin m))
    (h : ∀ i, (z i).toAdd = countFrame p i) :
    Torus.group (Fin m) z = PathClasses.loop (p.map continuous_snd) := by
  let a (i : Fin m) : Path one.upper one.upper :=
    p.map ((continuous_apply i).comp continuous_snd)
  have e : (fun i => degree.symm (z i)) = (fun i => PathClasses.loop (a i)) := by
    funext i
    apply degree.injective
    rw [MulEquiv.apply_symm_apply]
    exact congrArg Multiplicative.ofAdd ((h i).trans
      ((countFrame_eq p i).trans (Index.loop (a i))))
  change PathClasses.pi (Y:=fun _ : Fin m => Needle) (Torus.base (Fin m))
    (fun i => degree.symm (z i)) = _
  rw [e,PathClasses.pi_loop]
  rfl

theorem positioned_group {p : Path (startPoint m) (startPoint m)} (A : LabeledCut m)
    (j : ℤ) (h : ∀ i, countFrame p i = if i ∈ A.side then j else 0) :
    Torus.group (Fin m) (A.motion ^ (-j)).2 = PathClasses.loop (p.map continuous_snd) := by
  apply frame_group
  intro i
  change ((A.motion.2 ^ (-j)) i).toAdd = _
  rw [Pi.pow_apply,LabeledCut.frames,h i]
  by_cases hi : i ∈ A.side
  · rw [ite_eq_left hi,ite_eq_left hi,← ofAdd_zsmul,zsmul_eq_mul]
    simp
  rw [ite_eq_right hi,ite_eq_right hi,one_zpow]
  rfl

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
end
