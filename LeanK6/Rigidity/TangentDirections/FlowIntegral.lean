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

public import LeanK6.Rigidity.TangentDirections.FlowSuperposition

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
open Set
open scoped Classical unitInterval ContDiff

namespace FramedMotion
open Topology Filter

namespace PlaneFlow

open Metric

abbrev Curves := C(I,ℂ)
abbrev Params := ℝ × ℝ × ℂ

def constCurve : ℂ →L[ℝ] Curves where
  toFun z := ContinuousMap.const I z
  map_add' _ _ := ContinuousMap.ext fun _ => rfl
  map_smul' _ _ := ContinuousMap.ext fun _ => rfl
  cont := ContinuousMap.continuous_of_continuous_uncurry (fun z : ℂ => ContinuousMap.const I z)
    continuous_fst

def joinCurve : (ℝ × Curves) →L[ℝ] C(I,ℝ × ℂ) where
  toFun p := ⟨fun t => (p.1,p.2 t), continuous_const.prodMk p.2.continuous⟩
  map_add' _ _ := ContinuousMap.ext fun _ => rfl
  map_smul' _ _ := ContinuousMap.ext fun _ => rfl
  cont := ContinuousMap.continuous_of_continuous_uncurry
    (fun p : ℝ × Curves => (⟨fun t => (p.1,p.2 t), continuous_const.prodMk p.2.continuous⟩ : C(I,ℝ × ℂ)))
    ((continuous_fst.comp continuous_fst).prodMk ((continuous_snd.comp continuous_fst).eval
      continuous_snd))

def extend (u : Curves) (x : ℝ) := u (projIcc 0 1 zero_le_one x)

theorem extend_continuous (u : Curves) : Continuous (extend u) :=
  u.continuous.comp continuous_projIcc

def integ₀ : Curves →ₗ[ℝ] Curves where
  toFun u := ⟨fun t : I => ∫ r in (0:ℝ)..(t:ℝ), extend u r,
    (intervalIntegral.differentiable_integral_of_continuous (extend_continuous u)).continuous.comp
      continuous_subtypeVal⟩
  map_add' u v := ContinuousMap.ext fun _ =>
    intervalIntegral.integral_add ((extend_continuous u).intervalIntegrable _ _)
      ((extend_continuous v).intervalIntegrable _ _)
  map_smul' r v := ContinuousMap.ext fun _ => intervalIntegral.integral_smul r (extend v)

theorem integ_bound (u : Curves) : ‖integ₀ u‖ ≤ ‖u‖ := by
  rw [ContinuousMap.norm_le _ (norm_nonneg u)]
  intro t
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (f := extend u)
    (a := 0) (b := t) (C := ‖u‖) (fun _ _ => u.norm_coe_le_norm _)
  rw [sub_zero,abs_of_nonneg t.2.1] at h
  exact h.trans (mul_le_of_le_one_right (norm_nonneg u) t.2.2)

def integ : Curves →L[ℝ] Curves :=
  LinearMap.mkContinuous (E := Curves) (F := Curves) integ₀ 1 fun u =>
    (integ_bound u).trans (one_mul _).symm.le

def advance (X : ℝ × ℂ → ℂ) (hX : Continuous X) (q : Params × Curves) : Curves :=
  constCurve q.1.2.2 + q.1.2.1 • integ (superpose X hX (joinCurve (q.1.1,q.2)))

theorem advance_smooth {X : ℝ × ℂ → ℂ} (hX : ContDiff ℝ ∞ X) :
    ContDiff ℝ ∞ (advance X hX.continuous) := by
  have h₁ : ContDiff ℝ ∞ (fun q : Params × Curves => constCurve q.1.2.2) :=
    constCurve.contDiff.comp contDiff_fst.snd.snd
  have h₂ : ContDiff ℝ ∞ (fun q : Params × Curves => joinCurve (q.1.1,q.2)) :=
    joinCurve.contDiff.comp (contDiff_fst.fst.prodMk contDiff_snd)
  exact h₁.add (contDiff_fst.snd.fst.smul
    (integ.contDiff.comp ((superpose_smooth hX).comp h₂)))

end PlaneFlow

end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
