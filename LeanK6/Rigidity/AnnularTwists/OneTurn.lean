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

public import LeanK6.Rigidity.AnnularTwists.Deformation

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

theorem reverse {p : I → ℂ} (hp : Index.Good p) :
    Index.ind (fun t => p (unitInterval.symm t)) = -Index.ind p := by
  have e := Index.symm (Index.path hp)
  rw [← Index.ind_path,← Index.ind_path] at e
  exact e

theorem Profile.linearize (p : Profile χ) (c : Primitive.Coordinates A T q)
    (hL : T A.left = ((0:ℂ):TwoSphere)) :
    Index.ind (fun t => ring q (Circle.exp (χ (radius t)))) =
      Index.ind (fun t => ring q (Circle.exp (blend t (χ 1) 0))) := by
  let w (x : I × I) := blend x.1 (χ (radius x.2)) (blend x.2 (χ 1) 0)
  have cw : Continuous w := by
    have a : Continuous (fun t => χ (radius t)) :=
      p.cont.comp_continuous radius_cont radius_mem
    unfold w blend
    exact (((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).mul
      (a.comp continuous_snd))).add (by fun_prop)
  refine Index.hom (F:=fun x => ring q (Circle.exp (w x)))
    ⟨(axis_ring_cont c).comp (Circle.exp.continuous.comp cw),fun _ => axis_ring_ne c hL _⟩ ?_ ?_ ?_
  · intro s
    simp only [w,radius,blend_left,blend_right,p.finish,blend_same,p.one,Circle.exp_zero]
  · intro t
    rw [show w (0,t) = χ (radius t) from blend_left _ _]
  intro t
  rw [show w (1,t) = blend t (χ 1) 0 from blend_right _ _]

theorem Profile.once (p : Profile χ) (c : Primitive.Coordinates A T q)
    (hL : T A.left = ((0:ℂ):TwoSphere)) :
    let j := Index.ind (fun t => ring q (positiveCircle t))
    let k := Index.ind (fun t => ring q (Circle.exp (χ (radius t))))
    k = j ∨ k = -j := by
  dsimp only
  rw [p.linearize c hL]
  rcases p.begin with a|a
  · right
    have h (t : I) : Circle.exp (blend t (χ 1) 0) = positiveCircle (unitInterval.symm t) := by
      change Circle.exp _ = Circle.exp (2*Real.pi*(1-t.val))
      rw [a,blend,mul_zero,add_zero,mul_comm]
    have e : Index.Good (fun t => ring q (positiveCircle t)) :=
      ⟨(axis_ring_cont c).comp positiveCircle.continuous,fun _ => axis_ring_ne c hL _⟩
    rw [← reverse e]
    exact congrArg Index.ind (funext fun t => congrArg (ring q) (h t))
  left
  apply congrArg Index.ind
  funext t
  apply congrArg (ring q)
  rw [a,show blend t (-(2*Real.pi)) 0 = 2*Real.pi*t.val - 2*Real.pi by unfold blend;ring,
    Circle.exp_sub,Circle.exp_two_pi,div_one]
  rfl

end Polar

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
end
