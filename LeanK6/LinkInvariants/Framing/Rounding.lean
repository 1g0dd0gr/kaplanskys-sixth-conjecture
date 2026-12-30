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

public import LeanK6.LinkInvariants.SmoothApproximation.Vertices

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LeanK6.Divisibility.Framing

open LeanK6.Divisibility.LinkApprox Function Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def stagger (v : ℤ → E) (h : ℝ → ℝ) (x : ℝ) : E :=
  blend (v ⌊x⌋) (v (⌊x⌋ + 1)) (h (Int.fract x))

theorem continuous_stagger (v : ℤ → E) {h : ℝ → ℝ} (hc : Continuous h)
    (h₀ : h 0 = 0) (h₁ : h 1 = 1) (hm : MapsTo h (Icc 0 1) (Icc 0 1)) :
    Continuous (stagger v h) := by
  let d (t : ℝ) := h t - t
  have hd : Continuous (d ∘ Int.fract) :=
    (hc.sub continuous_id).continuousOn.comp_fract'' (by simp [h₀, h₁])
  have he : stagger v h = interpolate v ∘ (fun x => x + d (Int.fract x)) := by
    funext x
    have hx := hm (show Int.fract x ∈ Icc (0 : ℝ) 1 from
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)
    have hs : x + d (Int.fract x) = ⌊x⌋ + h (Int.fract x) := by
      unfold d
      linarith only [Int.fract_add_floor x]
    rw [comp_apply, hs, interpolate_eq v (k := ⌊x⌋) ⟨by linarith [hx.1], by linarith [hx.2]⟩,
      add_sub_cancel_left]
    rfl
  rw [he]
  exact (continuous_interpolate v).comp (continuous_id.add hd)

theorem stagger_add (v : ℤ → E) {h : ℝ → ℝ} (h₀ : h 0 = 0) (h₁ : h 1 = 1)
    (k : ℤ) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    stagger v h (k + r) = blend (v k) (v (k + 1)) (h r) := by
  rcases hr.2.eq_or_lt with hr' | hr'
  · rw [hr', h₁, blend_one, ← Int.cast_one, ← Int.cast_add]
    simp [stagger, h₀]
  · have e : ⌊(k : ℝ) + r⌋ = k := Int.floor_eq_iff.mpr ⟨by linarith [hr.1], by linarith⟩
    simp [stagger, Int.fract, e]

theorem periodic_stagger {n : ℕ} {v : ℤ → E} (hp : Periodic v (n : ℤ)) (h : ℝ → ℝ) :
    Periodic (fun t : ℝ => stagger v h (n * t)) 1 := by
  intro t
  have he : n * (t + 1) = n * t + ((n : ℤ) : ℝ) := by
    rw [mul_add, mul_one, Int.cast_natCast]
  simp only [stagger, he, Int.floor_add_intCast, Int.fract_add_intCast]
  rw [hp, add_right_comm, hp]

def cornerTime (r : ℝ) := min 1 (2 * r)

def edgeTime (r : ℝ) := max 0 (2 * r - 1)

@[simp] theorem cornerTime_zero : cornerTime 0 = 0 := by norm_num [cornerTime]
@[simp] theorem cornerTime_one : cornerTime 1 = 1 := by norm_num [cornerTime]
@[simp] theorem edgeTime_zero : edgeTime 0 = 0 := by norm_num [edgeTime]
@[simp] theorem edgeTime_one : edgeTime 1 = 1 := by norm_num [edgeTime]

theorem cornerTime_maps : MapsTo cornerTime (Icc 0 1) (Icc 0 1) :=
  fun _ h => ⟨le_min zero_le_one (mul_nonneg (by norm_num) h.1), min_le_left _ _⟩

theorem edgeTime_maps : MapsTo edgeTime (Icc 0 1) (Icc 0 1) :=
  fun _ h => ⟨le_max_left _ _, max_le zero_le_one (by linarith [h.2])⟩

variable {n : ℕ} [NeZero n]

theorem index_succ (n : ℕ) [NeZero n] (k : ℤ) :
    vertexIndex n (k + 1) = vertexIndex n k + 1 := by
  rw [← vertexIndex_succ, vertexIndex_val]
  apply Fin.ext
  apply Int.ofNat_inj.mp
  rw [vertexIndex_val, vertexIndex_val, Int.emod_add_emod]

theorem index_pred (n : ℕ) [NeZero n] (k : ℤ) :
    vertexIndex n (k - 1) = vertexIndex n k - 1 := by
  rw [eq_sub_iff_add_eq, ← index_succ, sub_add_cancel]

def edgeVector (v : Fin n → E) (k : Fin n) : E := v (k + 1) - v k

def velocity (v : Fin n → E) (k : Fin n) : E := (n : ℝ) • edgeVector v k

def roundedDirection (v : Fin n → E) (t : ℝ) : E :=
  stagger (repeatVertices (fun k => velocity v (k - 1))) cornerTime (n * t)

def roundedField (w : Fin n → E) (t : ℝ) : E :=
  stagger (repeatVertices w) edgeTime (n * t)

theorem continuous_roundedDirection (v : Fin n → E) : Continuous (roundedDirection v) :=
  (continuous_stagger _ (by unfold cornerTime; fun_prop)
    cornerTime_zero cornerTime_one cornerTime_maps).comp (continuous_const.mul continuous_id)

theorem continuous_roundedField (w : Fin n → E) : Continuous (roundedField w) :=
  (continuous_stagger _ (by unfold edgeTime; fun_prop)
    edgeTime_zero edgeTime_one edgeTime_maps).comp (continuous_const.mul continuous_id)

theorem periodic_roundedDirection (v : Fin n → E) : Periodic (roundedDirection v) 1 :=
  periodic_stagger (periodic_repeatVertices _) _

theorem periodic_roundedField (w : Fin n → E) : Periodic (roundedField w) 1 :=
  periodic_stagger (periodic_repeatVertices _) _

theorem roundedDirection_cell (v : Fin n → E) (t : ℝ) :
    roundedDirection v t =
      blend (velocity v (vertexIndex n (cell n t - 1))) (velocity v (vertexIndex n (cell n t)))
        (cornerTime (Int.fract (n * t))) := by
  unfold roundedDirection stagger repeatVertices cell
  simp only [index_succ, add_sub_cancel_right, index_pred]

theorem roundedField_cell (w : Fin n → E) (t : ℝ) :
    roundedField w t =
      blend (repeatVertices w (cell n t)) (repeatVertices w (cell n t + 1))
        (edgeTime (Int.fract (n * t))) := rfl

theorem rounded_interval (v w : Fin n → E) (k : Fin n) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    roundedDirection v ((k.val + r) / n) =
        blend (velocity v (k - 1)) (velocity v k) (cornerTime r) ∧
    roundedField w ((k.val + r) / n) = blend (w k) (w (k + 1)) (edgeTime r) := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have he : (n : ℝ) * ((k.val + r) / n) = ((k.val : ℤ) : ℝ) + r := by
    rw [mul_div_cancel₀ _ hn, Int.cast_natCast]
  unfold roundedDirection roundedField
  rw [he, stagger_add _ cornerTime_zero cornerTime_one _ hr,
    stagger_add _ edgeTime_zero edgeTime_one _ hr]
  simp only [repeatVertices, vertexIndex_coe, vertexIndex_succ, add_sub_cancel_right, and_self]

theorem rounded_corner (v w : Fin n → E) (k : Fin n) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    roundedDirection v ((k.val + u / 2) / n) = blend (velocity v (k - 1)) (velocity v k) u ∧
    roundedField w ((k.val + u / 2) / n) = w k := by
  have h := rounded_interval v w k
    (show u / 2 ∈ Icc (0 : ℝ) 1 from ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  rw [cornerTime, edgeTime, mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0),
    min_eq_right hu.2, max_eq_left (sub_nonpos.mpr hu.2), blend_zero] at h
  exact h

theorem rounded_edge (v w : Fin n → E) (k : Fin n) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    roundedDirection v ((k.val + (1 + u) / 2) / n) = velocity v k ∧
    roundedField w ((k.val + (1 + u) / 2) / n) = blend (w k) (w (k + 1)) u := by
  have h := rounded_interval v w k
    (show (1 + u) / 2 ∈ Icc (0 : ℝ) 1 from ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  rw [cornerTime, edgeTime, mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0),
    min_eq_left (by linarith [hu.1]), add_sub_cancel_left, max_eq_right hu.1, blend_one] at h
  exact h

end LeanK6.Divisibility.Framing
