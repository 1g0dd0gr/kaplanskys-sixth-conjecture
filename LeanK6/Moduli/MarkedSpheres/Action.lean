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

public import LeanK6.Moduli.MarkedSpheres.Phase

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open LeanK6.PeriodMaps.Spheres
open Topology Filter Finset
open scoped Classical
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}

def move (g : Gauge m r) (y : Ratios m) : Ratios m := fun i k j =>
  scale ((g.val i k).val / (g.val i j).val) (y i k j)

theorem move_one (y : Ratios m) : move (1 : Gauge m r) y = y := by
  funext i k j
  change scale ((1 : ℂˣ) / 1) _ = _
  rw [div_one,scale_one]

theorem move_mul (g h : Gauge m r) (y : Ratios m) : move (g*h) y = move g (move h y) := by
  funext i k j
  change scale ((g.val i k).val * (h.val i k).val / ((g.val i j).val * (h.val i j).val)) _ =
    scale _ (scale _ _)
  rw [← scale_mul,div_mul_div_comm]

theorem move_continuous (g : Gauge m r) : Continuous (move g) :=
  continuous_pi fun _ => continuous_pi fun _ => continuous_pi fun _ =>
    (scale _).continuous.comp (by fun_prop)

variable [NeZero r]

theorem phases_w (u : Roots m r) (x : Motion m) (i j : Fin m) :
    (x.1.val • u).w i j = ((phases r m x).val i j).val.val * u.w i j := by
  by_cases h : i = j
  · rw [h,Roots.diag,Roots.diag,mul_zero]
  change _ = ((turn r ^ exponent x i j : ℂˣ) : ℂ) * _
  rw [Roots.smul_w,ordered_right x.1.property,inv_one,Equiv.Perm.one_apply,Equiv.Perm.one_apply,
    exponent,ite_eq_right h]

theorem phases_action (x : Motion m) (p : Stable m r) :
    move (phases r m x) p.val = (x.1.val • p).val := by
  have h : (fun q : Stable m r => move (phases r m x) q.val) = fun q => (x.1.val • q).val := by
    refine dense_open.equalizer ((move_continuous _).comp continuous_subtypeVal)
      (continuous_subtypeVal.comp (continuous_const_smul _)) (funext fun u => ?_)
    change move _ u.ratio = (x.1.val • u.toStable).val
    rw [← Roots.smul_stable]
    funext i k j
    change scale _ ((u.w i k / u.w i j : ℂ) : OnePoint ℂ) =
      (((x.1.val • u).w i k / (x.1.val • u).w i j : ℂ) : OnePoint ℂ)
    rw [scale_coe,OnePoint.coe_eq_coe,Units.val_div_eq_div_val,phases_w,phases_w,div_mul_div_comm]
  exact congrFun h p

def rotate (g : Gauge m r) (x : Stable m r) : Stable m r :=
  ⟨move g x.val,by
    obtain ⟨b,rfl⟩ := phases_onto g
    rw [phases_action]
    exact Subtype.property _⟩

theorem rotate_one (x : Stable m r) : rotate 1 x = x := Subtype.ext (move_one _)
theorem rotate_mul (g h : Gauge m r) (x : Stable m r) : rotate (g*h) x = rotate g (rotate h x) :=
  Subtype.ext (move_mul g h x.val)

theorem project_rotate (g : Gauge m r) (x : Stable m r) : project (rotate g x) = project x := by
  funext i k j
  let u : Phase r := g.val i k / g.val i j
  have h : u.val.val ^ r = 1 := (mem_rootsOfUnity' r _).mp u.property
  change scale _ (power r (scale u.val (x.val i k j))) = scale _ (power r (x.val i k j))
  induction x.val i k j using OnePoint.rec with
  | infty => rfl
  | coe z => rw [scale_coe,power_coe,power_coe,mul_pow,h,one_mul]

theorem rotate_turns (g : Twisted m r) (p : Labelled m r) :
    rotate (turns m r g) p.proj = (g • p).proj := by
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective _ g
  rw [Labelled.motion_smul,Labelled.smul_proj]
  exact Subtype.ext (phases_action x _)

theorem labelled_invariant (g : Twisted m r) (p : Labelled m r) :
    forget (g • p).proj = forget p.proj := by
  rw [← rotate_turns,same_curve,project_rotate]

end LeanK6.Divisibility.Moduli
end
