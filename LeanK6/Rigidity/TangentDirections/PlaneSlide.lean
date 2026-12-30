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

public import LeanK6.Rigidity.TangentDirections.PlaneArc

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 8400
set_option maxRecDepth 4700

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open ColoredDisk ColoredDisk.FramedLifts Endpoint Set
open scoped Classical unitInterval ContDiff

namespace FramedMotion
open Topology Filter

namespace PlaneFlow

namespace Slide

def offset (w : ℂ) (s : I) : ℂ := max (2*(s:ℝ)-1) 0 • w

theorem offset_near (w : ℂ) {s : I} (h : (s:ℝ) < 1/2) : offset w s = 0 := by
  rw [offset,max_eq_right (by linarith),zero_smul]

@[simp] theorem offset_zero (w : ℂ) : offset w 0 = 0 := offset_near w (by norm_num)

@[simp] theorem offset_one (w : ℂ) : offset w 1 = w := by norm_num [offset]

theorem offset_continuous (w : ℂ) : Continuous (offset w) := by unfold offset; fun_prop

def quotient (H : PlaneFamily I) (p v w : ℂ) (q : I × I) : ℂ :=
  (q.2:ℝ)⁻¹ • (H.move q.1 (p + offset w q.2 + (q.2:ℝ) • v) -
    H.move q.1 (p + offset w q.2))

def vector (H : PlaneFamily I) (p v w : ℂ) (V : I × I → ℂ) (q : I × I) : ℂ :=
  if q.2 = 0 then V (q.1,0) else quotient H p v w q

variable {H : PlaneFamily I} {p v : ℂ} {V : I × I → ℂ} (w : ℂ)
  (h : Secants H.move p v V)
include h

theorem ne (hv : v ≠ 0) (q : I × I) : vector H p v w V q ≠ 0 := by
  rw [vector]
  split
  · exact h.nonzero _
  rename_i hs
  have e := unitInterval.coe_ne_zero.mpr hs
  exact smul_ne_zero (inv_ne_zero e) (sub_ne_zero.mpr ((H.bijective _).1.ne
    (fun k => smul_ne_zero e hv (add_left_cancel (k.trans (add_zero _).symm)))))

theorem continuous : Continuous (vector H p v w V) := by
  rw [continuous_iff_continuousAt]
  intro q
  by_cases hz : q.2 = 0
  · apply h.continuous.continuousAt.congr_of_eventuallyEq
    have hz' : (q.2:ℝ) < 1/2 := by simp [hz]
    filter_upwards [continuous_snd.subtypeVal.continuousAt.eventually
      (gt_mem_nhds hz')] with u hu
    rw [vector]
    split
    · rename_i e
      rw [←e]
    rename_i e
    rw [quotient,offset_near w hu,add_zero,←h.sec,inv_smul_smul₀ (unitInterval.coe_ne_zero.mpr e)]
  have c : Continuous (fun q : I × I => p + offset w q.2) :=
    continuous_const.add ((offset_continuous _).comp continuous_snd)
  have d : Continuous (fun q : I × I => H.move q.1 (p + offset w q.2 + (q.2:ℝ) • v)
      - H.move q.1 (p + offset w q.2)) :=
    (H.continuous.comp (continuous_fst.prodMk (c.add
      (continuous_snd.subtypeVal.smul continuous_const)))).sub
        (H.continuous.comp (continuous_fst.prodMk c))
  have e : ContinuousAt (quotient H p v w) q :=
    (continuous_snd.subtypeVal.continuousAt.inv₀
      (unitInterval.coe_ne_zero.mpr hz)).smul d.continuousAt
  apply e.congr_of_eventuallyEq
  filter_upwards [continuousAt_snd.eventually (isOpen_ne.mem_nhds hz)] with u hu
  exact ite_eq_right hu

theorem static {t : I} (e : H.move t = id) (s : I) : vector H p v w V (t,s) = v := by
  rw [vector]
  split
  · exact h.fixed e
  rename_i d
  change s ≠ 0 at d
  simp only [quotient,e,id_eq,add_sub_cancel_left,inv_smul_smul₀ (unitInterval.coe_ne_zero.mpr d)]

omit h in
theorem at_end (t : I)
    (u : H.move t (p+w) = p+w) (a : H.move t (p+w+v) = p+w+v) :
    vector H p v w V (t,1) = v := by simp [vector,quotient,u,a]

end Slide

end PlaneFlow

end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
