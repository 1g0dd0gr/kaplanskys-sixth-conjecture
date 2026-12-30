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

public import LeanK6.LinkInvariants.Limits.Differential
public import LeanK6.LinkInvariants.Regularization.Frame

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.LinkLimit
open Slabs Refinement LinkApprox Framing Spatial LeanK6.Statements.Links
open Set Filter Topology Function
open scoped Classical
variable {I J C E : Type*} {l : Filter I} {k : Filter J} {a b c d x t u r s : ℝ}
    {n m : ℕ} [NeZero n] [NeZero m] {D : Type}


open Regularization

def trim (a x : ℝ) : ℝ := min 1 (max 0 ((x-a)/(1-2*a)))

theorem trim_left (h : a ≤ 1/4) (p : x ≤ a) : trim a x = 0 := by
  rw [trim,max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)),min_eq_right zero_le_one]

theorem trim_right (h : a ≤ 1/4) (p : 1-a ≤ x) : trim a x = 1 := by
  rw [trim,min_eq_left]
  exact (le_max_of_le_right ((le_div_iff₀ (by linarith : 0 < 1-2*a)).mpr (by linarith)))

theorem trim_middle (h : a ≤ 1/4) (p : r ∈ Icc (0 : ℝ) 1) :
    trim a (a+(1-2*a)*r) = r := by
  rw [trim,add_sub_cancel_left,mul_div_cancel_left₀ _ (by linarith : 1-2*a ≠ 0),
    max_eq_right p.1,min_eq_right p.2]

theorem trim_progress (h : Width a) (p : r ∈ Icc (0 : ℝ) 1) :
    trim a (progress a r) = edgeTime r := by
  rcases le_total r (1/2) with q|q
  · rw [trim_left h.2 (le_of_abs_le (progress_corner h ⟨p.1,q⟩).1)]
    exact (max_eq_left (by linarith : 2*r-1 ≤ 0)).symm
  have e := (progress_edge h ⟨q,p.2⟩).2
  rw [progress,e,show -a+2*a*1=a by ring,trim_middle h.2 (edgeTime_maps p)]

def trimmed (n : ℕ) (a t : ℝ) : ℝ :=
  ((cell n t : ℝ) + trim a (Int.fract (n*t))) / n

theorem trimmed_eq (n : ℕ) [NeZero n] (h : a ∈ Icc (0 : ℝ) (1/4)) (j : ℤ)
    (p : r ∈ Icc (0 : ℝ) 1) : trimmed n a ((j+r)/n) = (j+trim a r)/n := by
  have u : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  rw [trimmed,LinkApprox.cell,mul_div_cancel₀ _ u]
  rcases p.2.eq_or_lt with e|e
  · rw [e,Int.floor_add_one,Int.floor_intCast,Int.fract_add_one,Int.fract_intCast,
      trim_left h.2 h.1,trim_right h.2 (by linarith [h.1]),Int.cast_add,Int.cast_one,add_zero]
  rw [Int.floor_intCast_add,Int.fract_intCast_add,Int.floor_eq_zero_iff.mpr ⟨p.1,e⟩,
    add_zero,Int.fract_eq_self.mpr ⟨p.1,e⟩]

theorem trimmed_progress (n : ℕ) [NeZero n] (h : Width a) (j : ℤ) (p : r ∈ Icc (0 : ℝ) 1) :
    trimmed n a ((j+progress a r)/n) = (j+edgeTime r)/n := by
  have u : a ∈ Icc (0 : ℝ) (1/4) := ⟨h.1.le,h.2⟩
  by_cases w : 0 ≤ progress a r
  · have m : progress a r ≤ 1 := by
      rcases le_total r (1/2) with q|q
      · exact (le_of_abs_le (progress_corner h ⟨p.1,q⟩).1).trans (by linarith [h.2])
      exact (progress_edge h ⟨q,p.2⟩).1.2.trans (by linarith [h.1])
    rw [trimmed_eq _ u j ⟨w,m⟩,trim_progress h p]
  have l : r ≤ 1/2 := le_of_not_gt (fun e => w (h.1.le.trans (progress_edge h ⟨e.le,p.2⟩).1.1))
  have z := (abs_le.mp (progress_corner h ⟨p.1,l⟩).1).1
  rw [show (j:ℝ)+progress a r = ((j-1:ℤ):ℝ)+(1+progress a r) by push_cast; ring,
    trimmed_eq _ u (j-1) ⟨by linarith [h.2],by linarith⟩,
    trim_right h.2 (by linarith),Int.cast_sub,Int.cast_one,sub_add_cancel,
    edgeTime,max_eq_left (by linarith),add_zero]

theorem trimmed_sync (n : ℕ) [NeZero n] (h : Width a) (t : ℝ) :
    trimmed n a (sync n a t) = pause n t :=
  trimmed_progress n h (cell n t) ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩


@[simp] theorem trimmed_zero (n : ℕ) [NeZero n] (t : ℝ) : trimmed n 0 t = t := by
  have h : trim 0 (Int.fract (n*t)) = Int.fract (n*t) := by
    simp [trim,min_eq_right (Int.fract_lt_one _).le]
  rw [trimmed,h,LinkApprox.cell,add_comm,Int.fract_add_floor,
    mul_div_cancel_left₀ _ (by exact_mod_cast NeZero.ne n)]

theorem trimmed_add (n : ℕ) [NeZero n] (a t : ℝ) :
    trimmed n a (t+1) = trimmed n a t + 1 := by
  have h : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have m : n*(t+1) = n*t+ ((n:ℤ):ℝ) := by rw [mul_add,mul_one,Int.cast_natCast]
  unfold trimmed LinkApprox.cell
  rw [m,Int.floor_add_intCast,Int.fract_add_intCast,Int.cast_add,Int.cast_natCast,
    add_right_comm,add_div,div_self h]

theorem continuous_trimmed (n : ℕ) {A : I → ℝ} [TopologicalSpace I] (c : Continuous A)
    (q : ∀ i, A i ∈ Icc (0 : ℝ) (1/4)) :
    Continuous (fun p : I × ℝ => trimmed n (A p.1) p.2) := by
  let d (p : I × ℝ) (x : ℝ) := trim (A p.1) x - x
  have h : Continuous (uncurry d) := by
    have e (p : (I × ℝ) × ℝ) : 1-2*A p.1.1 ≠ 0 := by linarith [(q p.1.1).2]
    unfold uncurry d trim
    fun_prop (disch:=exact e)
  have m := h.continuousOn.comp_fract (f:=d) (s:=fun p : I × ℝ => n*p.2)
    (by fun_prop) (by
      intro p
      have b := q p.1
      simp [d,trim_left b.2 b.1,trim_right b.2 (by linarith [b.1] : 1-A p.1 ≤ 1)])
  have b : (fun p : I × ℝ => trimmed n (A p.1) p.2) =
      (fun p : I × ℝ => (n*p.2+d p (Int.fract (n*p.2)))/n) := by
    funext p
    unfold trimmed d LinkApprox.cell
    congr 1
    linarith only [Int.fract_add_floor (n*p.2)]
  rw [b]
  exact ((continuous_const.mul continuous_snd).add m).div_const _

end LeanK6.Divisibility.LinkLimit
end

