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

public import LeanK6.LinkInvariants.FramingMotion.Charge

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanK6.Divisibility.FramingMotion
open LeanK6.Divisibility.LinkPosition

variable {A : Type*} {σ : Equiv.Perm A} {x y z X : A → ℝ} {v i j : A} {t h : ℝ}

theorem edgeAt_level (z : A → ℝ) (e : y v = t) (he : σ i = v ∨ i = v)
    (ha : Above σ y i t ∨ Below σ y i t) : edgeAt σ z y i t = z v := by
  subst t
  rcases he with rfl|rfl
  · apply xAt_second
    intro eq
    simp [Above,Below,eq] at ha
  · exact edgeAt_first _ _ _ _

theorem charge_birth_at (a : AtMove σ x y z t (.birth v i j)) (hh : t < h) :
    charge σ x y z v = if edgeAt σ z y i h < edgeAt σ z y j h then 1 else 0 := by
  rw [charge_birth a]
  cases a with
  | birth v i j e hi hl hr ho =>
    have he : edgeAt σ z y i t = edgeAt σ z y j t :=
      (edgeAt_level z e hi.first (.inl hl)).trans (edgeAt_level z e hi.second (.inl hr)).symm
    have hf : edgeAt σ z y i h < edgeAt σ z y j h ↔
        edgeSlope σ z y i < edgeSlope σ z y j := by
      refine ⟨fun lt => ?_,fun hs => lt_after he hs hh⟩
      by_contra! hs
      rw [edge_shift σ z y i t h,edge_shift σ z y j t h,he] at lt
      exact not_lt.mpr (add_le_add_right (mul_le_mul_of_nonneg_right hs
        (sub_nonneg.mpr hh.le)) _) lt
    simp only [hf]

theorem charge_death_at (a : AtMove σ x y z t (.death v i j)) (hh : h < t) :
    charge σ x y z v = if edgeAt σ z y i h < edgeAt σ z y j h then -1 else 0 := by
  rw [charge_death a]
  cases a with
  | death v i j e hi hl hr ho =>
    have he : edgeAt σ z y i t = edgeAt σ z y j t :=
      (edgeAt_level z e hi.first (.inr hl)).trans (edgeAt_level z e hi.second (.inr hr)).symm
    have hf : edgeAt σ z y i h < edgeAt σ z y j h ↔
        edgeSlope σ z y j < edgeSlope σ z y i := by
      refine ⟨fun lt => ?_,fun hs => lt_before he hs hh⟩
      by_contra! hs
      rw [edge_shift σ z y i t h,edge_shift σ z y j t h,he] at lt
      exact not_lt.mpr (add_le_add_right (mul_le_mul_of_nonpos_right hs
        (sub_nonpos.mpr hh.le)) _) lt
    simp only [hf]

variable {P : A → Bool} {b : Bool}

theorem opposite_crossing (hu : up σ y i ≠ up σ y j)
    (hi : P i = true) (hj : P j = true) (b : Bool) :
    crossingSign σ y P (.cross i j b) = if b then -1 else 1 := by
  cases hi' : up σ y i <;> cases hj' : up σ y j <;> cases b <;>
    simp [hi',hj',hi,hj,edgeSign,crossingSign] at hu ⊢

theorem exchange_birth (a : AtMove σ x y z t (.birth v i j))
    (a' : AtMove σ X y z t (.birth v j i)) (hh : t < h)
    (hne : edgeAt σ z y i h ≠ edgeAt σ z y j h)
    (ho : b = true ↔ edgeAt σ z y i h < edgeAt σ z y j h)
    (hi : P i = true) (hj : P j = true) :
    charge σ x y z v - charge σ X y z v + crossingSign σ y P (.cross j i b) = 0 := by
  have hu : up σ y j ≠ up σ y i := by
    cases a with
    | birth _ _ _ e h hl hr _ => rw [h.up_birth e hl hr]; simp
  rw [charge_birth_at a hh,charge_birth_at a' hh,opposite_crossing hu hj hi]
  rcases lt_or_gt_of_ne hne with h|h
  · simp [ho.mpr h,h,not_lt.mpr h.le]
  · have hb : b ≠ true := fun e => not_lt.mpr h.le (ho.mp e)
    simp [hb,h,not_lt.mpr h.le]

theorem exchange_death (a : AtMove σ x y z t (.death v i j))
    (a' : AtMove σ X y z t (.death v j i)) (hh : h < t)
    (hne : edgeAt σ z y i h ≠ edgeAt σ z y j h)
    (ho : b = true ↔ edgeAt σ z y j h < edgeAt σ z y i h)
    (hi : P i = true) (hj : P j = true) :
    charge σ x y z v - charge σ X y z v + crossingSign σ y P (.cross i j b) = 0 := by
  have hu : up σ y i ≠ up σ y j := by
    cases a with
    | death _ _ _ e h hl hr _ => rw [h.up_death e hl hr]; simp
  rw [charge_death_at a hh,charge_death_at a' hh,opposite_crossing hu hi hj]
  rcases lt_or_gt_of_ne hne with h|h
  · have hb : b ≠ true := fun e => not_lt.mpr h.le (ho.mp e)
    simp [hb,h,not_lt.mpr h.le]
  · simp [ho.mpr h,h,not_lt.mpr h.le]

end LeanK6.Divisibility.FramingMotion
