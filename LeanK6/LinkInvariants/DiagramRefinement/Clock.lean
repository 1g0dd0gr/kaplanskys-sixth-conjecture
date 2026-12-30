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

public import LeanK6.LinkInvariants.DiagramRefinement.Subdivide

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4200

namespace LeanK6.Divisibility.Refinement
open LinkPosition Slabs Set Filter Topology
open scoped Classical
variable {V : Type*} {σ : Equiv.Perm V} {x y z X Y Z : V → ℝ}
    {i j k v : V} {a b c t u h : ℝ}

open LinkApprox Framing Spatial LeanK6.Statements.Links
variable {C E : Type*} {n m : ℕ} [NeZero n] [NeZero m]
    {k : Fin n} {j : Fin m} {r : ℝ}

def peak (n m : ℕ) (t : ℝ) :=
  ((LinkApprox.cell n t : ℝ) + cornerTime (m * Int.fract (n * t))) / n

def clock (n m : ℕ) (t : ℝ) := (peak n m t + pause (n*m) t) / 2

theorem continuous_peak (n m : ℕ) [NeZero m] : Continuous (peak n m) := by
  let d (x : ℝ) := cornerTime (m*x) - x
  have hd : Continuous d := by unfold d cornerTime; fun_prop
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast NeZero.pos m
  have hc := hd.continuousOn.comp_fract'' (by
    simp [d,cornerTime,min_eq_left (show (1 : ℝ) ≤ 2 * m by linarith)])
  have he : peak n m = (fun t => (n * t + d (Int.fract (n * t))) / (n : ℝ)) := by
    funext t
    unfold peak d LinkApprox.cell
    congr 1
    linarith only [Int.fract_add_floor (n * t)]
  rw [he]
  have h : Continuous (fun t : ℝ => n * t) := continuous_const.mul continuous_id
  exact (h.add (hc.comp h)).div_const _

theorem peak_add (n : ℕ) [NeZero n] (m : ℕ) (t : ℝ) :
    peak n m (t+1) = peak n m t + 1 := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have he : n * (t + 1) = n * t + ((n : ℤ) : ℝ) := by
    rw [mul_add,mul_one,Int.cast_natCast]
  unfold peak LinkApprox.cell
  rw [he,Int.floor_add_intCast,Int.fract_add_intCast,Int.cast_add,Int.cast_natCast,
    add_right_comm,add_div,div_self hn]

theorem clock_continuous (n m : ℕ) [NeZero m] : Continuous (clock n m) :=
  ((continuous_peak n m).add (continuous_pause _)).div_const _

theorem clock_add (n m : ℕ) [NeZero n] [NeZero m] (t : ℝ) :
    clock n m (t+1) = clock n m t + 1 := by
  rw [clock,peak_add,pause_add_one,clock]
  ring

theorem cell_parts (k : Fin n) (hr : r ∈ Ico (0 : ℝ) 1) :
    (LinkApprox.cell n ((k.val+r)/n) : ℝ) = k.val ∧ Int.fract (n*((k.val+r)/n)) = r := by
  have p : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have h : ⌊(k.val : ℝ)+r⌋ = (k.val : ℤ) := Int.floor_eq_iff.mpr (by
    rw [Int.cast_natCast]
    exact ⟨le_add_of_nonneg_right hr.1,add_lt_add_right hr.2 _⟩)
  rw [LinkApprox.cell,Int.fract,mul_div_cancel₀ _ p,h,Int.cast_natCast,add_sub_cancel_left]
  exact ⟨rfl,rfl⟩

def adjustedTime (j : Fin m) (r : ℝ) := (cornerTime (j.val+r) + ratio j (edgeTime r))/2

theorem clock_joint (k : Fin n) (j : Fin m) (hr : r ∈ Ico (0 : ℝ) 1) :
    clock n m (((joint k j).val+r)/((n*m : ℕ) : ℝ)) = (k.val + adjustedTime j r)/n := by
  have p : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  have u := cell_parts (joint k j) hr
  have v := cell_parts k (ratio_strict j hr)
  unfold clock pause
  rw [u.1,u.2,joint_time k j (edgeTime r),joint_time,peak,v.1,v.2]
  rw [show (m : ℝ) * ratio j r = (j.val : ℝ) + r from mul_div_cancel₀ _ p]
  unfold adjustedTime
  ring

theorem timed (j : Fin m) (h : r ∈ Icc (0 : ℝ) 1) :
    adjustedTime j r ∈ Icc (0 : ℝ) 1 ∧
      cornerTime (adjustedTime j r) = (if j = 0 then cornerTime r else 1) ∧
      edgeTime (adjustedTime j r) = ratio j (edgeTime r) := by
  have p := ratio_mem j (edgeTime_maps h)
  have z := cornerTime_maps h
  have q : cornerTime (j.val+r) = if j = 0 then cornerTime r else 1 := by
    by_cases e : j = 0
    · simp [e]
    have u : (1 : ℝ) ≤ j.val := by
      have hh : 1 ≤ j.val := Nat.one_le_iff_ne_zero.mpr (by simpa using e)
      exact_mod_cast hh
    rw [ite_eq_right e,cornerTime,min_eq_left (by linarith [h.1])]
  have d : cornerTime (j.val+r) = 1 ∨ j = 0 ∧ edgeTime r = 0 := by
    rw [q]
    by_cases e : j = 0
    · rw [ite_eq_left e]
      rcases le_total 1 (2*r) with l|l
      · exact .inl (min_eq_left l)
      exact .inr ⟨e,max_eq_left (by linarith)⟩
    exact .inl (ite_eq_right e)
  rw [← q]
  unfold adjustedTime
  rcases d with e|⟨rfl,e⟩
  · rw [e]
    refine ⟨⟨by linarith [p.1],by linarith [p.2]⟩,min_eq_left (by linarith [p.1]),?_⟩
    change max 0 (2 * ((1 + ratio j (edgeTime r))/2) - 1) = _
    rw [max_eq_right (by linarith [p.1])]
    ring
  rw [e,ratio_zero,Fin.val_zero,Nat.cast_zero,zero_add,add_zero]
  exact ⟨⟨by linarith [z.1],by linarith [z.2]⟩,
    by change min 1 _ = _; rw [min_eq_right (by linarith [z.2])]; ring,
    max_eq_left (by linarith [z.2])⟩

end LeanK6.Divisibility.Refinement
end

