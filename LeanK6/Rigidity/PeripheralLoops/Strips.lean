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

public import LeanK6.Rigidity.PeripheralLoops.Routes

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.BoundaryRigidity.Peripheral

open CategoryTheory Topology Filter
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open Moduli Orbifold
open scoped unitInterval Classical



namespace Plane
open Paths

def sameSide (a b x : ℝ) : Prop := (a < x ∧ b < x) ∨ (x < a ∧ x < b)

theorem blend_strict {a b x : ℝ} (t : I) (ha : a < x) (hb : b < x) :
    (1-(t:ℝ))*a + (t:ℝ)*b < x := by
  have h := mul_le_mul_of_nonneg_left (le_max_left a b) (sub_nonneg.mpr t.property.2)
  have k := mul_le_mul_of_nonneg_left (le_max_right a b) t.property.1
  linarith [max_lt ha hb]

theorem blend_avoids {a b x : ℝ} (t : I) (h : sameSide a b x) :
    (1-(t:ℝ))*a + (t:ℝ)*b ≠ x := by
  rcases h with ⟨h,k⟩|⟨h,k⟩
  · exact (blend_strict t h k).ne
  linarith [blend_strict t (neg_lt_neg h) (neg_lt_neg k)]

variable {x y : P}

theorem stripe (h : clear x.val) (k : clear y.val)
    (h₀ : sameSide x.val.re y.val.re 0) (h₁ : sameSide x.val.re y.val.re 1) :
    switch h = switch k := by
  let p : I → ℂ := fun t => join ((1-(t:ℝ))*x.val.re+(t:ℝ)*y.val.re)
    ((1-(t:ℝ))*x.val.im+(t:ℝ)*y.val.im)
  have a (t : I) : clear (p t) := by
    unfold p clear
    rw [join_re]
    exact ⟨blend_avoids t h₀,blend_avoids t h₁⟩
  let γ : Path x y := {
    toFun t := ⟨p t,allowed (b:=false) (Or.inl (a t))⟩
    continuous_toFun := by apply Continuous.subtype_mk; unfold p join; fun_prop
    source' := Subtype.ext (Complex.ext (by simp [p]) (by simp [p]))
    target' := Subtype.ext (Complex.ext (by simp [p]) (by simp [p])) }
  exact (switch_along γ a h k).symm

def outside : Bool → P
  | false => ⟨-(1:ℂ)/2,by norm_num⟩
  | true => ⟨1+(1:ℂ)/2,by norm_num⟩

theorem away (b : Bool) : clear (outside b).val := by
  cases b <;> norm_num [clear,outside]

def loop (b : Bool) : Loops :=
  if b then (switch (away b))⁻¹ else switch (away b)

theorem switch_mem (A : Subgroup Loops) (h : ∀ b, loop b ∈ A)
    (e : clear x.val) : switch e ∈ A := by
  by_cases l : x.val.re < 0
  · rw [stripe e (away false) (.inl ⟨l,by norm_num [outside]⟩)
      (.inl ⟨by linarith,by norm_num [outside]⟩)]
    exact h false
  by_cases u : 1 < x.val.re
  · rw [stripe e (away true) (.inr ⟨by linarith,by norm_num [outside]⟩)
      (.inr ⟨u,by norm_num [outside]⟩)]
    exact (A.inv_mem_iff (x:=switch (away true))).mp (h true)
  have c : clear center.val := by norm_num [clear,center]
  rw [stripe e c (.inr ⟨lt_of_le_of_ne (le_of_not_gt l) e.1.symm,by norm_num [center]⟩)
    (.inl ⟨lt_of_le_of_ne (le_of_not_gt u) e.2,by norm_num [center]⟩),switch_center]
  exact A.one_mem

end Plane

end LeanK6.Divisibility.BoundaryRigidity.Peripheral
end
