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

public import LeanK6.Rigidity.Cohomology.Sphere.PointShift
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul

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
open ColoredDisk ColoredDisk.FramedLifts Endpoint
open scoped Classical unitInterval

namespace FramedMotion

open Local

variable {m : ℕ}

def center (x : Ordered m) (i : Fin m) : ℂ := x.1.val i
def tangent (x : Ordered m) (i : Fin m) : ℂ := (x.2 i).val

theorem tangent_ne (x : Ordered m) (i : Fin m) : tangent x i ≠ 0 := (x.2 i).property

@[fun_prop]
theorem continuous_center (i : Fin m) : Continuous (fun x : Ordered m => center x i) :=
  (continuous_apply i).comp (continuous_subtypeVal.comp continuous_fst)

@[fun_prop]
theorem continuous_tangent (i : Fin m) : Continuous (fun x : Ordered m => tangent x i) :=
  continuous_subtypeVal.comp ((continuous_apply i).comp continuous_snd)

def germ (x y : Ordered m) (i : Fin m) (z : ℂ) : ℂ :=
  center y i + (tangent y i / tangent x i) * (z - center x i)

theorem germ_center (x y : Ordered m) (i : Fin m) :
    germ x y i (center x i) = center y i := by simp [germ]

theorem germ_refl (x : Ordered m) (i : Fin m) (z : ℂ) : germ x x i z = z := by
  rw [germ,div_self (tangent_ne x i),one_mul,add_sub_cancel]

theorem germ_comp (x y w : Ordered m) (i : Fin m) (z : ℂ) :
    germ y w i (germ x y i z) = germ x w i z := by
  rw [germ,germ,germ,add_sub_cancel_left,← mul_assoc,
    div_mul_div_cancel₀ (tangent_ne y i)]

theorem germ_deriv (x y : Ordered m) (i : Fin m) (z : ℂ) :
    HasDerivAt (germ x y i) (tangent y i / tangent x i) z := by
  simpa only [mul_one,sub_zero] using!
    (((hasDerivAt_id' z).sub (hasDerivAt_const z (center x i))).const_mul
      (tangent y i / tangent x i)).const_add (center y i)

namespace Local

def translate (r : ℝ) (x y : Ordered m) (i : Fin m) : ℂ :=
  (center y i - center x i) / r

def scale (r : ℝ) (x y : Ordered m) (i : Fin m) : ℂ :=
  (tangent y i / tangent x i - 1) / r

def move (r : ℝ) (x y : Ordered m) (i : Fin m) (z : ℂ) : ℂ :=
  correction r (translate r x y i) (scale r x y i) (z - center x i)

def shift (r : ℝ) (x y : Ordered m) (z : ℂ) : ℂ := ∑ i, move r x y i z
def step (r : ℝ) (x y : Ordered m) (z : ℂ) : ℂ := z + shift r x y z
def cost (r : ℝ) (x y : Ordered m) : ℝ :=
  ∑ i, (‖translate r x y i‖ * amplitudeCost r + ‖scale r x y i‖ * gripCost r)

def Separate (r : ℝ) (x : Ordered m) : Prop :=
  ∀ i j, i ≠ j → 3*r ≤ ‖center x i - center x j‖

theorem scale_self (r : ℝ) (x : Ordered m) (i : Fin m) : scale r x x i = 0 := by
  rw [scale,div_self (tangent_ne x i),sub_self,zero_div]

theorem cost_self (r : ℝ) (x : Ordered m) : cost r x x = 0 := by
  simp [cost,translate,scale_self]

theorem step_self (r : ℝ) (x : Ordered m) (z : ℂ) : step r x x z = z := by
  simp [step,shift,move,correction,translate,scale_self]

theorem continuous_scale (r : ℝ) (i : Fin m) :
    Continuous (fun q : Ordered m × Ordered m => scale r q.1 q.2 i) :=
  ((((continuous_tangent i).comp continuous_snd).div
    ((continuous_tangent i).comp continuous_fst) (fun x => tangent_ne x.1 i)).sub
      continuous_const).div_const _

theorem continuous_cost (r : ℝ) :
    Continuous (fun q : Ordered m × Ordered m => cost r q.1 q.2) := by
  unfold cost
  apply continuous_finsetSum
  intro i _
  exact ((Continuous.norm ((Continuous.sub ((continuous_center i).comp continuous_snd)
    ((continuous_center i).comp continuous_fst)).div_const _)).mul continuous_const).add
      ((continuous_scale _ i).norm.mul continuous_const)

theorem continuous_step (r : ℝ) :
    Continuous (fun q : Ordered m × Ordered m × ℂ => step r q.1 q.2.1 q.2.2) := by
  refine (continuous_snd.comp continuous_snd).add (continuous_finsetSum _ fun i _ => ?_)
  refine (correction_continuous r).comp (Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_))
  · exact (((continuous_center i).comp (continuous_fst.comp continuous_snd)).sub
      ((continuous_center i).comp continuous_fst)).div_const _
  · exact (continuous_scale r i).comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  · exact (continuous_snd.comp continuous_snd).sub ((continuous_center i).comp continuous_fst)

theorem cost_nonneg (r : ℝ) (x y : Ordered m) : 0 ≤ cost r x y := by
  unfold cost
  exact Finset.sum_nonneg fun _ _ => by positivity

theorem shift_bound (r : ℝ) (x y : Ordered m) (z w : ℂ) :
    ‖shift r x y z - shift r x y w‖ ≤ cost r x y * ‖z-w‖ := by
  rw [shift,shift,← Finset.sum_sub_distrib,cost,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have h := correction_bound r (translate r x y i) (scale r x y i)
    (z - center x i) (w - center x i)
  rwa [sub_sub_sub_cancel_right] at h

theorem step_bijective {r : ℝ} {x y : Ordered m} (hc : cost r x y < 1) :
    Function.Bijective (step r x y) :=
  perturb_bijective (cost_nonneg _ _ _) hc (shift_bound r x y)

open scoped ContDiff

theorem step_regular {r : ℝ} {x y : Ordered m} (hc : cost r x y < 1) :
    PlaneRegular (step r x y) := by
  apply PlaneRegular.perturbation _ (cost_nonneg _ _ _) hc (shift_bound r x y)
  unfold shift
  apply ContDiff.sum
  intro i _
  exact (correction_smooth r (translate r x y i) (scale r x y i)).comp
    (contDiff_id.sub contDiff_const)

theorem move_outer {r : ℝ} (hr : 0 < r) {x : Ordered m} (y : Ordered m)
    (i : Fin m) {z : ℂ} (hz : 2*r ≤ ‖z-center x i‖) :
    move r x y i z = 0 := correction_outer hr hz _ _

theorem step_germ {r : ℝ} (hr : 0 < r) {x : Ordered m} (hs : Separate r x)
    (y : Ordered m) (i : Fin m) {z : ℂ} (hz : ‖z - center x i‖ ≤ r) :
    step r x y z = germ x y i z := by
  rw [step,shift,Finset.sum_eq_single i]
  · have rn : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    rw [move,correction_inner hr hz,translate,scale,div_mul_cancel₀ _ rn,← mul_assoc,
      div_mul_cancel₀ _ rn,germ]
    ring
  · intro j _ hji
    apply move_outer hr
    have h := hs i j (Ne.symm hji)
    have e := dist_triangle (center x i) z (center x j)
    simp only [dist_eq_norm,norm_sub_rev (center x i) z] at e
    linarith
  · simp

theorem step_fixed {r : ℝ} (hr : 0 < r) {R : ℝ} {x : Ordered m}
    (hx : ∀ i, ‖center x i‖ ≤ R) (y : Ordered m) {z : ℂ} (hz : R + 2*r ≤ ‖z‖) :
    step r x y z = z := by
  rw [step,shift,Finset.sum_eq_zero,add_zero]
  intro i _
  exact move_outer hr y i ((show 2*r ≤ ‖z‖ - ‖center x i‖ by linarith [hx i]).trans
    (norm_sub_norm_le _ _))

end Local

end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
