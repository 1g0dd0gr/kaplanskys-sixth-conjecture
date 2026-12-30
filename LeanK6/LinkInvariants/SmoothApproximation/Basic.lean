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

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LeanK6.Divisibility.LinkApprox
open Function Set Filter Topology

variable {C E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Embedded (f : C → ℝ → E) : Prop :=
  ∀ i j s t, f i s = f j t → i = j ∧ ∃ k : ℤ, s = t + k

structure C1Link (C E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  curve : C → ℝ → E
  periodic : ∀ i, Periodic (curve i) 1
  smooth : ∀ i, ContDiff ℝ 1 (curve i)
  immersed : ∀ i t, deriv (curve i) t ≠ 0
  embedded : Embedded curve

def blend (a b : E) (u : ℝ) : E :=
  (1 - u) • a + u • b

@[simp] theorem blend_zero (a b : E) : blend a b 0 = a := by simp [blend]

@[simp] theorem blend_one (a b : E) : blend a b 1 = b := by simp [blend]

@[simp] theorem blend_self (a : E) (u : ℝ) : blend a a u = a := by
  rw [blend, ← add_smul, sub_add_cancel, one_smul]

def grid (n : ℕ) (k : ℤ) : ℝ := (k : ℝ) / n

def interpolate (v : ℤ → E) (x : ℝ) : E :=
  blend (v ⌊x⌋) (v (⌊x⌋ + 1)) (Int.fract x)

def polygon (v : ℤ → E) (n : ℕ) (t : ℝ) : E :=
  interpolate v (n * t)

def samples (f : ℝ → E) (n : ℕ) (k : ℤ) : E := f (grid n k)

def secant (f : ℝ → E) (n : ℕ) : ℝ → E :=
  polygon (samples f n) n

def deformTo (f : ℝ → E) (n : ℕ) (v : ℤ → E) (u t : ℝ) : E :=
  blend (f t) (polygon v n t) u

def deform (f : ℝ → E) (n : ℕ) : ℝ → ℝ → E :=
  deformTo f n (samples f n)

def Nearby (f : ℝ → E) (n : ℕ) (v : ℤ → E) : Prop :=
  ∀ k, ‖v k - f (grid n k)‖ ≤ (1 / (n : ℝ)) ^ 2

variable {f : ℝ → E} {v : ℤ → E} {n : ℕ} {k : ℤ} {u t : ℝ}

omit [NormedSpace ℝ E] in
theorem samples_nearby (f : ℝ → E) (n : ℕ) : Nearby f n (samples f n) := by
  intro k
  rw [samples, sub_self, norm_zero]
  exact sq_nonneg _

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem periodic_add_int {g : ℝ → E} (h : Periodic g 1) (t : ℝ) (k : ℤ) :
    g (t + k) = g t := by
  simpa only [mul_one] using h.int_mul k t

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem periodic_fract {g : ℝ → E} (h : Periodic g 1) (t : ℝ) :
    g (Int.fract t) = g t := by
  simpa only [Int.fract, mul_one] using h.sub_int_mul_eq (x := t) ⌊t⌋

@[simp] theorem interpolate_intCast (v : ℤ → E) (k : ℤ) :
    interpolate v k = v k := by
  simp [interpolate]

theorem interpolate_eq (v : ℤ → E) {x : ℝ} (hx : x ∈ Icc (k : ℝ) (k + 1)) :
    interpolate v x = blend (v k) (v (k + 1)) (x - k) := by
  rcases hx.2.eq_or_lt with he | hl
  · rw [he, add_sub_cancel_left, blend_one, ← Int.cast_one, ← Int.cast_add,
      interpolate_intCast]
  · have hk : ⌊x⌋ = k := Int.floor_eq_iff.mpr ⟨hx.1, hl⟩
    simp [interpolate, Int.fract, hk]

theorem continuous_interpolate (v : ℤ → E) : Continuous (interpolate v) := by
  have con (k : ℤ) : ContinuousOn (interpolate v) (Icc (k : ℝ) (k + 1)) := by
    refine (continuousOn_congr (f := fun x => blend (v k) (v (k + 1)) (x - k))
      (fun _ h => interpolate_eq v h)).mpr ?_
    unfold blend
    fun_prop
  rw [continuous_iff_continuousAt]
  intro x
  rcases (Int.floor_le x).eq_or_lt with he | hl
  · rw [← he]
    let k := ⌊x⌋
    have h₁ := con (k - 1)
    rw [Int.cast_sub, Int.cast_one, sub_add_cancel] at h₁
    have h₂ := con k
    have hu := (h₁ k ⟨by linarith, le_rfl⟩).union (h₂ k ⟨le_rfl, by linarith⟩)
    rw [Icc_union_Icc_eq_Icc (by linarith) (by linarith)] at hu
    exact hu.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  · exact (con ⌊x⌋).continuousAt (Icc_mem_nhds hl (Int.lt_floor_add_one x))

theorem continuous_polygon (v : ℤ → E) (n : ℕ) : Continuous (polygon v n) :=
  (continuous_interpolate v).comp (continuous_const.mul continuous_id)

theorem continuous_secant (f : ℝ → E) (n : ℕ) : Continuous (secant f n) :=
  continuous_polygon _ _

theorem continuous_deformTo (hf : Continuous f) (n : ℕ) (v : ℤ → E) :
    Continuous (fun p : ℝ × ℝ => deformTo f n v p.1 p.2) := by
  unfold deformTo blend
  exact ((continuous_const.sub continuous_fst).smul (hf.comp continuous_snd)).add
    (continuous_fst.smul ((continuous_polygon _ _).comp continuous_snd))

theorem continuous_deform (hf : Continuous f) (n : ℕ) :
    Continuous (fun p : ℝ × ℝ => deform f n p.1 p.2) :=
  continuous_deformTo hf n _

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem periodic_samples (hf : Periodic f 1) (n : ℕ) :
    Periodic (samples f n) (n : ℤ) := by
  intro k
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  have hn' : (n : ℝ) ≠ 0 := by positivity
  unfold samples grid
  rw [Int.cast_add, Int.cast_natCast, add_div, div_self hn', hf]

theorem periodic_polygon (hv : Periodic v (n : ℤ)) :
    Periodic (polygon v n) 1 := by
  intro t
  have ht : n * (t + 1) = n * t + ((n : ℤ) : ℝ) := by
    rw [mul_add, mul_one, Int.cast_natCast]
  unfold polygon interpolate
  rw [ht, Int.floor_add_intCast, Int.fract_add_intCast, hv, add_right_comm, hv]

theorem periodic_secant (hf : Periodic f 1) (n : ℕ) :
    Periodic (secant f n) 1 :=
  periodic_polygon (periodic_samples hf n)

theorem periodic_deformTo (hf : Periodic f 1) (hv : Periodic v (n : ℤ)) (u : ℝ) :
    Periodic (deformTo f n v u) 1 := by
  intro t
  rw [deformTo, hf, periodic_polygon hv, deformTo]

theorem periodic_deform (hf : Periodic f 1) (n : ℕ) (u : ℝ) :
    Periodic (deform f n u) 1 :=
  periodic_deformTo hf (periodic_samples hf n) u

@[simp] theorem deformTo_zero (f : ℝ → E) (n : ℕ) (v : ℤ → E) :
    deformTo f n v 0 = f := by
  funext t
  exact blend_zero _ _

@[simp] theorem deformTo_one (f : ℝ → E) (n : ℕ) (v : ℤ → E) :
    deformTo f n v 1 = polygon v n := by
  funext t
  exact blend_one _ _

@[simp] theorem deform_zero (f : ℝ → E) (n : ℕ) : deform f n 0 = f :=
  deformTo_zero _ _ _

@[simp] theorem deform_one (f : ℝ → E) (n : ℕ) : deform f n 1 = secant f n :=
  deformTo_one _ _ _

theorem polygon_grid (v : ℤ → E) (hn : 0 < n) (k : ℤ) :
    polygon v n (grid n k) = v k := by
  rw [polygon, grid, mul_div_cancel₀ _ (by positivity), interpolate_intCast]

theorem secant_grid (f : ℝ → E) (hn : 0 < n) (k : ℤ) :
    secant f n (grid n k) = f (grid n k) :=
  polygon_grid _ hn _

theorem polygon_eq (v : ℤ → E) (hn : 0 < n)
    (ht : t ∈ Icc (grid n k) (grid n (k + 1))) :
    polygon v n t = blend (v k) (v (k + 1)) (n * t - k) := by
  have hn' : 0 < (n : ℝ) := by positivity
  have hl := (div_le_iff₀ hn').mp ht.1
  have hr := (le_div_iff₀ hn').mp ht.2
  rw [Int.cast_add, Int.cast_one] at hr
  exact interpolate_eq v (x := n * t) (by rw [mul_comm]; exact ⟨hl, hr⟩)

theorem polygon_edge (v : ℤ → E) (hn : 0 < n) (k : ℤ) (hu : u ∈ Icc (0 : ℝ) 1) :
    polygon v n (((k : ℝ) + u) / n) = blend (v k) (v (k + 1)) u := by
  rw [polygon, mul_div_cancel₀ _ (by positivity),
    interpolate_eq v (k := k) ⟨by linarith [hu.1], by linarith [hu.2]⟩,
    add_sub_cancel_left]

end LeanK6.Divisibility.LinkApprox
