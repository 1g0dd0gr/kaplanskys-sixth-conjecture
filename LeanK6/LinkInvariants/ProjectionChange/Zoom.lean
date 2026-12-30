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

public import LeanK6.LinkInvariants.ProjectionChange.Rays

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.StereoChange
open LinkLimit LinkApprox Framing LeanK6.Statements.Links
open Set Filter Topology Function
open scoped Classical
variable {I J C E : Type*} {l : Filter I} {k : Filter J} {a b c d x t u r s : ℝ}
    {n m : ℕ} [NeZero n] [NeZero m] {D : Type}


variable {f : E3 → E3} {A B : End3} {q x : E3} {X : I → E3} {R : I → ℝ}

def zoom (f : E3 → E3) (A : End3) (q : E3) (a : ℝ) (x : E3) : E3 :=
  if a = 0 then A (x-q) else a⁻¹ • (f (focus q a x)-f q)

@[simp] theorem zoom_zero (f : E3 → E3) (A : End3) (q x : E3) :
    zoom f A q 0 x = A (x-q) := by simp [zoom]

@[simp] theorem zoom_one (f : E3 → E3) (A : End3) (q x : E3) :
    zoom f A q 1 x = f x - f q := by simp [zoom]

theorem zoom_error (f : E3 → E3) (A : End3) (q x : E3) (r : ℝ) :
    ‖zoom f A q r x - A (x-q)‖ =
    ‖x-q‖ * (‖focus q r x - q‖⁻¹ *
      ‖f (focus q r x) - f q - A (focus q r x - q)‖) := by
  by_cases e : r = 0
  · simp [e]
  by_cases g : x = q
  · simp [g,zoom,focus,e]
  have m : zoom f A q r x - A (x-q) =
      r⁻¹ • (f (focus q r x) - f q - A (focus q r x - q)) := by
    have p : focus q r x - q = r • (x-q) := by simp [focus]
    rw [zoom,ite_eq_right e,p,map_smul,smul_sub _ _ (r • A (x-q)),inv_smul_smul₀ e]
  rw [m,norm_smul,Real.norm_eq_abs,abs_inv,
    show focus q r x - q = r • (x-q) by simp [focus],norm_smul,Real.norm_eq_abs,
    mul_inv,← mul_assoc,← mul_assoc,mul_comm ‖x-q‖,mul_assoc |r|⁻¹ ‖x-q‖ ‖x-q‖⁻¹,
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr g)),mul_one]

theorem focus_tends (q : E3) (p : Tendsto R l (𝓝 a)) (u : Tendsto X l (𝓝 x)) :
    Tendsto (fun i => focus q (R i) (X i)) l (𝓝 (focus q a x)) :=
  tendsto_const_nhds.add (p.smul (u.sub_const q))

theorem zoom_tends_zero (d : HasFDerivAt f A q) (p : Tendsto R l (𝓝 0))
    (u : Tendsto X l (𝓝 x)) :
    Tendsto (fun i => zoom f A q (R i) (X i)) l (𝓝 (zoom f A q 0 x)) := by
  have w := focus_tends q p u
  rw [focus_zero] at w
  have m := ((u.sub_const q).norm).mul ((hasFDerivAt_iff_tendsto.mp d).comp w)
  rw [mul_zero] at m
  have h : Tendsto (fun i => zoom f A q (R i) (X i) - A (X i-q)) l (𝓝 0) := by
    exact squeeze_zero_norm (fun i => le_of_eq (zoom_error f A q (X i) (R i))) m
  simpa only [zero_add,sub_add_cancel,zoom_zero,comp_apply] using
    h.add ((A.continuous.tendsto _).comp (u.sub_const q))

theorem zoom_tends (d : HasFDerivAt f A q) (p : Tendsto R l (𝓝 a))
    (u : Tendsto X l (𝓝 x)) (g : ContinuousAt f (focus q a x)) :
    Tendsto (fun i => zoom f A q (R i) (X i)) l (𝓝 (zoom f A q a x)) := by
  by_cases e : a = 0
  · subst a; exact zoom_tends_zero d p u
  rw [zoom,ite_eq_right e]
  apply ((p.inv₀ e).smul ((g.tendsto.comp (focus_tends q p u)).sub_const _)).congr'
  filter_upwards [p.eventually_ne e] with i hi
  rw [zoom,ite_eq_right hi]
  rfl

end LeanK6.Divisibility.StereoChange
end

