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

public import LeanK6.Rigidity.TangentDirections.FlowWhole
public import LeanK6.Rigidity.TangentDirections.FlowImplicit
public import LeanK6.Rigidity.TangentDirections.FlowIntegral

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

namespace Uniform

variable {X : ℝ × ℂ → ℂ} (h : Uniform X)

theorem continuous_run (t : ℝ) (z : ℂ) : Continuous (h.run t z) :=
  continuous_iff_continuousAt.mpr fun s => (h.deriv t z s).continuousAt

def curve (q : Params) : Curves :=
  ⟨fun s => h.run q.1 q.2.2 (q.2.1 * (s:ℝ)),
    (h.continuous_run _ _).comp (continuous_const.mul continuous_subtypeVal)⟩

theorem curve_eq (q : Params) : advance X h.smooth.continuous (q,h.curve q) = h.curve q := by
  obtain ⟨t,d,z⟩ := q
  let F (x : ℝ) := X (t,h.run t z x)
  let u := superpose X h.smooth.continuous (joinCurve (t,h.curve (t,d,z)))
  have c : Continuous F := h.smooth.continuous.comp (continuous_const.prodMk (h.continuous_run t z))
  apply ContinuousMap.ext
  intro s
  change z + d • (∫ x in (0:ℝ)..(s:ℝ), extend u x) = h.run t z (d * (s:ℝ))
  have e : EqOn (extend u) (fun x => F (0 + d*x)) (uIcc 0 (s:ℝ)) := by
    rw [uIcc_of_le s.2.1]
    intro x hx
    rw [extend,projIcc_of_mem zero_le_one (show x ∈ Icc (0:ℝ) 1 from
      ⟨hx.1,hx.2.trans s.2.2⟩)]
    change _ = F (0 + d*x)
    rw [zero_add]
    rfl
  rw [intervalIntegral.integral_congr e,intervalIntegral.smul_integral_comp_add_mul,
    mul_zero,zero_add,zero_add,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h.deriv t z x)
      (c.intervalIntegrable _ _),h.run_zero,add_sub_cancel]

theorem advance_lip (q : Params) (u v : Curves) :
    ‖advance X h.smooth.continuous (q,u) - advance X h.smooth.continuous (q,v)‖ ≤
      |q.2.1| * h.K * ‖u-v‖ := by
  let G (w : Curves) := superpose X h.smooth.continuous (joinCurve (q.1,w))
  have d : ‖G u - G v‖ ≤ h.K * ‖u-v‖ := by
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro s
    exact (lipschitzWith_iff_norm_sub_le.mp (h.lip q.1) (u s) (v s)).trans
      (mul_le_mul_of_nonneg_left ((u-v).norm_coe_le_norm s) h.K.coe_nonneg)
  unfold advance
  rw [add_sub_add_left_eq_sub]
  change ‖q.2.1 • integ (G u) - q.2.1 • integ (G v)‖ ≤ _
  have e : q.2.1 • integ (G u) - q.2.1 • integ (G v) = q.2.1 • integ (G u-G v) := by
    rw [map_sub]
    exact (smul_sub q.2.1 (integ (G u)) (integ (G v))).symm
  rw [e,mul_assoc]
  exact (norm_smul q.2.1 (integ (G u-G v))).trans_le
    (mul_le_mul_of_nonneg_left ((integ_bound _).trans d) (abs_nonneg _))

def eval (q : Params) : ℂ := h.run q.1 q.2.2 q.2.1

theorem step (q : Params) (d : |q.2.1| * h.K < 1) : ContDiffAt ℝ ∞ h.eval q := by
  have k : ContDiffAt ℝ ∞ h.curve q :=
    fixed_smooth (K := fun x : Params => |x.2.1| * h.K) (advance_smooth h.smooth)
      h.curve_eq (fun _ => by positivity) h.advance_lip q (by fun_prop) d
  have e : h.eval = (ContinuousMap.evalCLM ℝ (1:I)) ∘ h.curve := by
    funext y
    change h.run y.1 y.2.2 y.2.1 = h.run y.1 y.2.2 (y.2.1 * ((1:I):ℝ))
    simp
  rw [e]
  exact (ContinuousMap.evalCLM ℝ (1:I)).contDiff.contDiffAt.comp q k

theorem repeated (n : ℕ) (q : Params) (d : |q.2.1| * h.K < 1) :
    ContDiffAt ℝ ∞ (fun x : Params => h.run x.1 x.2.2 (n*x.2.1)) q := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,h.run_zero]
    exact contDiffAt_snd.snd
  | succ n ih =>
    simp only [Nat.cast_succ,add_mul,one_mul,←h.run_add]
    exact (h.step (q.1,q.2.1,h.run q.1 q.2.2 (n*q.2.1)) d).fun_comp q
      (contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk ih))

theorem eval_smooth : ContDiff ℝ ∞ h.eval := by
  rw [contDiff_iff_contDiffAt]
  intro q
  obtain ⟨n,hn⟩ := exists_nat_gt (|q.2.1| * h.K)
  have h₀ : (0:ℝ) < n := lt_of_le_of_lt (by positivity) hn
  let A := fun x : Params => (x.1,x.2.1 / n,x.2.2)
  have m : ContDiff ℝ ∞ A := by unfold A; fun_prop
  have d : |(A q).2.1| * h.K < 1 := by
    change |q.2.1 / n| * h.K < 1
    rw [abs_div,abs_of_pos h₀,div_mul_eq_mul_div,div_lt_one h₀]
    exact hn
  have e := (h.repeated n (A q) d).fun_comp q m.contDiffAt
  simp only [A,mul_div_cancel₀ _ h₀.ne'] at e
  exact e

end Uniform

end PlaneFlow

end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
