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

public import LeanK6.Rigidity.TangentDirections.PlaneSmooth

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

structure Arc (H : I → ℂ → ℂ) (p v : ℂ) (W : I × I → ℂ) : Prop where
  continuous : Continuous W
  origin : ∀ t, W (t,0) = v
  sec : ∀ t s : I, H t (p + (s:ℝ) • v) = p + (s:ℝ) • W (t,s)

variable {H : I → ℂ → ℂ} {p v : ℂ} {W : I × I → ℂ}

theorem Arc.point (h : Arc H p v W) (t : I) : H t p = p := by simpa using h.sec t 0

def average (J : I → ℂ → ℂ) (p : ℂ) (W : I × I → ℂ) (q : I × I) :=
  ∫ r in (0:ℝ)..1, fderiv ℝ (J q.1) (p + r • ((q.2:ℝ) • W q)) (W q)

namespace Arc

variable {J : I → ℂ → ℂ} (a : Arc H p v W) (h : Spatial J)
include a

include h in
theorem average_continuous : Continuous (average J p W) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  have c : Continuous (fun q : (I × I) × ℝ => W q.1) := a.continuous.comp continuous_fst
  exact (h.deriv.comp ((continuous_fst.comp continuous_fst).prodMk
    (continuous_const.add (continuous_snd.smul
      ((continuous_snd.comp continuous_fst).subtypeVal.smul c))))).clm_apply c

theorem average_zero (t : I) : average J p W (t,0) = fderiv ℝ (J t) p v := by
  simp [average,a.origin]

include h in
theorem average_sec (t s : I) :
    (s:ℝ) • average J p W (t,s) = J t (H t (p + (s:ℝ) • v)) - J t (H t p) := by
  let w := W (t,s)
  let u (r : ℝ) := p + r • ((s:ℝ) • w)
  let g (r : ℝ) := fderiv ℝ (J t) (u r) w
  have c : Continuous g :=
    (h.deriv.comp (continuous_const.prodMk
      (continuous_const.add (continuous_id.smul continuous_const)))).clm_apply continuous_const
  have d (r : ℝ) : HasDerivAt (J t ∘ u) ((s:ℝ) • g r) r := by
    have e : HasDerivAt u ((s:ℝ) • w) r := by
      have e := ((hasDerivAt_id' r).smul_const ((s:ℝ) • w)).const_add p
      rw [one_smul] at e
      exact e
    rw [show (s:ℝ) • g r = fderiv ℝ (J t) (u r) ((s:ℝ) • w) by rw [map_smul]]
    exact (h.diff t _).hasFDerivAt.comp_hasDerivAt _ e
  change (s:ℝ) • (∫ r in (0:ℝ)..1, g r) = _
  rw [←intervalIntegral.integral_smul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => d r)
      (((continuous_const (y := (s:ℝ))).smul c).intervalIntegrable _ _),a.sec,a.point]
  simp [u,w]

end Arc

structure Secants (H : I → ℂ → ℂ) (p v : ℂ) (V : I × I → ℂ) : Prop where
  continuous : Continuous V
  nonzero : ∀ t, V (t,0) ≠ 0
  sec : ∀ t s : I, (s:ℝ) • V (t,s) = H t (p + (s:ℝ) • v) - H t p

theorem Secants.fixed (h : Secants H p v W) {t : I} (e : H t = id) : W (t,0) = v := by
  have c : Continuous (fun s => W (t,s)) :=
    h.continuous.comp (continuous_const.prodMk continuous_id)
  have d : EqOn (fun s => W (t,s)) (fun _ => v) ({0}ᶜ : Set I) := by
    intro s hs
    have u := h.sec t s
    rw [e,id_eq,id_eq,add_sub_cancel_left] at u
    exact smul_right_injective ℂ (unitInterval.coe_ne_zero.mpr hs) u
  exact congrFun (Continuous.ext_on (dense_compl_singleton (0:I)) c continuous_const d) 0

end PlaneFlow

end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
