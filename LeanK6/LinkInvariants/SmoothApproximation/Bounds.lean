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

public import LeanK6.LinkInvariants.SmoothApproximation.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LeanK6.Divisibility.LinkApprox
open Set

def cell (n : ℕ) (t : ℝ) : ℤ := ⌊(n : ℝ) * t⌋

variable {n : ℕ} {k l : ℤ} {s t r u w ε h : ℝ}

theorem grid_succ (n : ℕ) (k : ℤ) :
    grid n (k + 1) = grid n k + 1 / (n : ℝ) := by
  rw [grid, grid, Int.cast_add, Int.cast_one, add_div]

theorem grid_mono (n : ℕ) : Monotone (grid n) := by
  intro i j hij
  exact div_le_div_of_nonneg_right (Int.cast_le.mpr hij) (Nat.cast_nonneg _)

theorem grid_spacing (n : ℕ) (hkl : k < l) :
    1 / (n : ℝ) ≤ grid n l - grid n k := by
  have h := grid_mono n (show k + 1 ≤ l from hkl)
  rw [grid_succ] at h
  linarith

theorem cell_mono (n : ℕ) : Monotone (cell n) := by
  intro x y hxy
  exact Int.floor_mono (mul_le_mul_of_nonneg_left hxy (Nat.cast_nonneg _))

theorem mem_cell (hn : 0 < n) (t : ℝ) :
    t ∈ Icc (grid n (cell n t)) (grid n (cell n t + 1)) := by
  have hn' : 0 < (n : ℝ) := by positivity
  unfold cell grid
  rw [mem_Icc, div_le_iff₀ hn', le_div_iff₀ hn', Int.cast_add, Int.cast_one,
    mul_comm t]
  exact ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩

theorem blend_grid (hn : 0 < n) (k : ℤ) (x : ℝ) :
    blend (grid n k) (grid n (k + 1)) (n * x - k) = x := by
  simp only [grid, blend, smul_eq_mul, Int.cast_add, Int.cast_one]
  field_simp
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {D a b c a' b' : E} {v : ℤ → E} {f : ℝ → E}

def SlopeBound (D : E) (ε s t : ℝ) (a b : E) : Prop :=
  ‖b - a - (t - s) • D‖ ≤ ε * (t - s)

namespace SlopeBound

theorem refl (D : E) (ε s : ℝ) (a : E) : SlopeBound D ε s s a a := by
  simp [SlopeBound]

theorem trans (hab : SlopeBound D ε s t a b) (hbc : SlopeBound D ε t r b c) :
    SlopeBound D ε s r a c := by
  unfold SlopeBound at *
  rw [show c - a - (r - s) • D =
      (b - a - (t - s) • D) + (c - b - (r - t) • D) by module]
  exact (norm_add_le _ _).trans ((add_le_add hab hbc).trans_eq (by ring))

theorem along (hab : SlopeBound D ε s t a b) (huw : u ≤ w) :
    SlopeBound D ε (blend s t u) (blend s t w) (blend a b u) (blend a b w) := by
  unfold SlopeBound at *
  rw [show blend s t w - blend s t u = (w - u) * (t - s) by
        simp only [blend, smul_eq_mul]; ring,
      show blend a b w - blend a b u - ((w - u) * (t - s)) • D =
        (w - u) • (b - a - (t - s) • D) by unfold blend; module,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr huw)]
  exact (mul_le_mul_of_nonneg_left hab (sub_nonneg.mpr huw)).trans_eq (by ring)

theorem combine (hab : SlopeBound D ε s t a b) (hab' : SlopeBound D ε s t a' b')
    (hu : u ∈ Icc (0 : ℝ) 1) :
    SlopeBound D ε s t (blend a a' u) (blend b b' u) := by
  unfold SlopeBound at *
  rw [show blend b b' u - blend a a' u - (t - s) • D =
      (1 - u) • (b - a - (t - s) • D) + u • (b' - a' - (t - s) • D) by
        unfold blend; module]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hu.2), abs_of_nonneg hu.1]
  exact (add_le_add (mul_le_mul_of_nonneg_left hab (sub_nonneg.mpr hu.2))
    (mul_le_mul_of_nonneg_left hab' hu.1)).trans_eq (by ring)

theorem perturb (hab : SlopeBound D (ε / 2) s t a b)
    (ha : ‖a' - a‖ ≤ h ^ 2) (hb : ‖b' - b‖ ≤ h ^ 2)
    (hh : 0 ≤ h) (hst : h ≤ t - s) (hε : 4 * h ≤ ε) :
    SlopeBound D ε s t a' b' := by
  unfold SlopeBound at *
  rw [show b' - a' - (t - s) • D =
      (b - a - (t - s) • D) + ((b' - b) - (a' - a)) by abel]
  refine (norm_add_le _ _).trans ?_
  have he : 2 * h ^ 2 ≤ ε / 2 * (t - s) :=
    calc
      _ = (2 * h) * h := by ring
      _ ≤ _ := mul_le_mul (by linarith) hst hh (by linarith)
  linarith only [hab, (norm_sub_le _ _).trans (add_le_add hb ha), he]

theorem on_edge (hn : 0 < n)
    (hv : SlopeBound D ε (grid n k) (grid n (k + 1)) (v k) (v (k + 1)))
    (hs : s ∈ Icc (grid n k) (grid n (k + 1)))
    (ht : t ∈ Icc (grid n k) (grid n (k + 1))) (hst : s ≤ t) :
    SlopeBound D ε s t (polygon v n s) (polygon v n t) := by
  have h : n * s - (k : ℝ) ≤ n * t - (k : ℝ) :=
    sub_le_sub (mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg n)) le_rfl
  rw [polygon_eq v hn hs, polygon_eq v hn ht]
  simpa only [blend_grid hn] using hv.along h

theorem polygon_of_cells (hn : 0 < n) (hst : s ≤ t)
    (hs : SlopeBound D ε (grid n (cell n s)) (grid n (cell n s + 1))
      (v (cell n s)) (v (cell n s + 1)))
    (ht : SlopeBound D ε (grid n (cell n t)) (grid n (cell n t + 1))
      (v (cell n t)) (v (cell n t + 1)))
    (hgap : cell n s + 1 ≤ cell n t →
      SlopeBound D ε (grid n (cell n s + 1)) (grid n (cell n t))
        (v (cell n s + 1)) (v (cell n t))) :
    SlopeBound D ε s t (polygon v n s) (polygon v n t) := by
  have h₁ := mem_cell hn s
  have h₂ := mem_cell hn t
  rcases (cell_mono n hst).eq_or_lt with he | hl
  · rw [← he] at h₂
    exact hs.on_edge hn h₁ h₂ hst
  · have ha := hs.on_edge hn h₁ (right_mem_Icc.mpr (h₁.1.trans h₁.2)) h₁.2
    have hb := ht.on_edge hn (left_mem_Icc.mpr (h₂.1.trans h₂.2)) h₂ h₂.1
    rw [polygon_grid v hn] at ha hb
    exact (ha.trans (hgap hl)).trans hb

theorem dist_slope (hst : s < t) (hb : SlopeBound D ε s t (f s) (f t)) :
    dist (slope f s t) D ≤ ε := by
  have hp := sub_pos.mpr hst
  unfold SlopeBound at hb
  rw [dist_eq_norm, slope_def_module,
    show (t - s)⁻¹ • (f t - f s) - D =
      (t - s)⁻¹ • (f t - f s - (t - s) • D) by
        rw [smul_sub _ (f t - f s) _, inv_smul_smul₀ hp.ne'],
    norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp)]
  exact (inv_mul_le_iff₀ hp).mpr (by rwa [mul_comm])

end SlopeBound

end LeanK6.Divisibility.LinkApprox
