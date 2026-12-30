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
variable {χ : ℝ → ℝ}

theorem circle_index {p : Path (1:Circle) 1} {j : ℤ}
    (e : PathClasses.loop p = PathClasses.loop positiveCircle ^ j) :
    Index.ind (fun t => (p t : ℂ)) = j := by
  let H : Circle → Needle := fun v => ⟨v,v.coe_ne_zero⟩
  have hc : Continuous H := continuous_subtypeVal.subtype_mk _
  have k := congrArg (Geo.push hc 1) e
  rw [map_zpow,Geo.push_loop,Geo.push_loop] at k
  have r := Index.power k
  rw [← Index.ind_path,← Index.ind_path] at r
  change Index.ind (fun t => (p t : ℂ)) = j * Index.ind (fun t => (positiveCircle t : ℂ)) at r
  rwa [Index.positive,mul_one] at r

theorem stretch (p : Path (1:Circle) 1) {r : I → ℝ} (c : Continuous r)
    (h : ∀ t, 0 < r t) (e : r 0 = r 1) :
    Index.ind (fun t => (r t : ℂ) * (p t:ℂ)) = Index.ind (fun t => (p t:ℂ)) := by
  let F (z : I × I) := (↑(blend z.1 (r z.2) 1) : ℂ) * (p z.2:ℂ)
  refine Index.hom (F:=F) ⟨?_,?_⟩ ?_ ?_ ?_
  · have b := (continuous_subtypeVal.comp p.continuous).comp (continuous_snd (X:=I))
    exact (Complex.continuous_ofReal.comp (by unfold blend; fun_prop)).mul b
  · exact fun z => mul_ne_zero
      (Complex.ofReal_ne_zero.mpr (blend_pos z.1 (h z.2) one_pos).ne') (p z.2).coe_ne_zero
  · intro s
    simp only [F,e,p.source,p.target]
  · intro t
    simp only [F,blend_left]
  intro t
  simp only [F,blend_right,Complex.ofReal_one,one_mul]

theorem common_index (f : Fixed U G) (h : Zone U a b) (D : Distortion G Q) {j : ℤ}
    (e : PathClasses.loop (D.common f h) = PathClasses.loop positiveCircle ^ j) :
    turn G ((a/2:ℝ):ℂ) = j := by
  have hp := half_pos h.positive
  let r t := ‖radial G t (a/2)‖
  have c : Continuous r := (f.regular.shrink_continuous.comp
    (continuous_id.prodMk continuous_const)).norm
  have k : r 0 = r 1 := by
    simp only [r,radial,shrink_start,shrink_finish,id_eq]
    rw [f.small h _ (by rw [Complex.norm_real,Real.norm_of_nonneg hp.le];exact half_lt_self h.positive)]
  have t := (stretch (D.common f h) c (D.radial_pos hp) k).trans (circle_index e)
  refine Eq.trans ?_ t
  exact congrArg Index.ind (funext fun u => (D.phase_mul hp u).symm)

end Polar

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
end
