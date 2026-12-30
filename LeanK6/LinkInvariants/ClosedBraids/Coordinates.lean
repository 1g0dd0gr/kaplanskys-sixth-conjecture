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
public import LeanK6.LinkInvariants.ClosedBraids.Motion

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanK6.Divisibility.SpatialBraid

open LeanK6.ColoredSpheres.Braid LeanK6.PeriodMaps.Sphere.Geo

variable {m : ℕ}

open LeanK6.PeriodMaps.Atlas
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def horizontal (x : Conf m) (i : Fin m) := (x.val i).re

def depth (x : Conf m) (i : Fin m) := (x.val i).im

theorem horizontal_permute (x : Conf m) (g : Perm m) (i : Fin m) :
    horizontal (permute g x) i = horizontal x (g i) := rfl

theorem depth_permute (x : Conf m) (g : Perm m) (i : Fin m) :
    depth (permute g x) i = depth x (g i) := rfl

theorem horizontal_origin (i : Fin m) : horizontal (origin m) i = i.val := rfl

theorem horizontal_injective (m : ℕ) : Function.Injective (horizontal (origin m)) :=
  fun _ _ e => Fin.ext (Nat.cast_injective (R := ℝ) e)

def progress (b : Bool) (t : I) : ℝ :=
  ease (if b then 2 * t.val - 1 else 2 * t.val)

theorem progress_mem (b : Bool) (t : I) : progress b t ∈ unitInterval := ease_mem _

def mix (p : ℝ) (i j : Fin m) : ℝ := (1 - p) * i.val + p * j.val

theorem mix_lt {p : ℝ} (hp : p ∈ unitInterval) {i j k l : Fin m} (hi : i < j) (hk : k < l) :
    mix p i k < mix p j l := by
  have h : (i.val : ℝ) < j.val := Nat.cast_lt.mpr hi
  have h' : (k.val : ℝ) < l.val := Nat.cast_lt.mpr hk
  unfold mix
  rcases eq_or_lt_of_le hp.1 with e | e
  · simp [← e, h]
  · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h.le (sub_nonneg.mpr hp.2))
      (mul_lt_mul_of_pos_left h' e)

theorem s_twice (a : Edge m) (i : Fin m) : a.s (a.s i) = i := a.s.symm_apply_apply _

namespace Letter

def mark (a : Letter m) : I :=
  if a.over then ⟨3/4, by constructor <;> norm_num⟩ else ⟨1/4, by constructor <;> norm_num⟩

theorem mark_inside (a : Letter m) : 0 < a.mark.val ∧ a.mark.val < 1 := by
  unfold mark
  split <;> norm_num

theorem coordinates (a : Letter m) (t : I) (i : Fin m) :
    horizontal (a.travel t) i = mix (progress a.over t) i (a.edge.s i) ∧
    depth (a.travel t) i = mix (progress (!a.over) t) i (a.edge.s i) := by
  unfold travel
  cases h : a.over <;> simp only [Bool.not_true, Bool.not_false, ite_true, Bool.false_eq_true,
    ite_false, overPath, underPath, Path.trans_apply, progress]
  all_goals split
  all_goals
    first
    | rw [ease_before (show 2 * t.val - 1 ≤ 0 by linarith)]
    | rw [ease_after (show 1 ≤ 2 * t.val by linarith)]
    simp [depart, pace, ease_flip, horizontal, depth, Path.cast, Path.map, Path.map', Path.symm, Sheet.start, Sheet.lerp,
      permute, Sheet.diagram, origin, mix, s_twice, unitInterval.symm]
    (try constructor) <;> ring

theorem unmoved (a : Letter m) (t : I) {i : Fin m} (hl : i ≠ a.edge.l) (hr : i ≠ a.edge.r) :
    (a.travel t).val i = (origin m).val i := by
  have ⟨h,k⟩ := a.coordinates t i
  apply Complex.ext
  · rw [show ((a.travel t).val i).re = _ from h, a.edge.fixed hl hr]
    change mix _ i i = i.val
    unfold mix
    ring
  · rw [show ((a.travel t).val i).im = _ from k, a.edge.fixed hl hr]
    change mix _ i i = i.val
    unfold mix
    ring

theorem slots (a : Letter m) (t : I) :
    horizontal (a.travel t) a.edge.l = a.edge.i + progress a.over t ∧
    horizontal (a.travel t) a.edge.r = a.edge.i + 1 - progress a.over t ∧
    depth (a.travel t) a.edge.l = a.edge.i + progress (!a.over) t ∧
    depth (a.travel t) a.edge.r = a.edge.i + 1 - progress (!a.over) t := by
  rw [(a.coordinates t _).1, (a.coordinates t _).1, (a.coordinates t _).2,
      (a.coordinates t _).2, a.edge.s_l, a.edge.s_r]
  simp only [mix, Edge.l, Edge.r, Nat.cast_add, Nat.cast_one]
  exact ⟨by ring, by ring, by ring, by ring⟩

theorem others_ordered (a : Letter m) (t : I) {i j : Fin m} (h : i < j)
    (h' : ¬(i = a.edge.l ∧ j = a.edge.r)) :
    horizontal (a.travel t) i < horizontal (a.travel t) j := by
  rw [(a.coordinates t _).1, (a.coordinates t _).1]
  exact mix_lt (progress_mem _ _) h (a.edge.ordered h h')

theorem progress_iff (a : Letter m) (t : I) :
    progress a.over t = 1 / 2 ↔ t = a.mark := by
  rw [← Subtype.val_inj]
  unfold mark progress
  rw [ease_half_iff]
  cases h : a.over <;> simp <;> constructor <;> intro <;> linarith

theorem ties (a : Letter m) (t : I) {i j : Fin m} (h : i ≠ j)
    (e : horizontal (a.travel t) i = horizontal (a.travel t) j) :
    t = a.mark ∧ ((i = a.edge.l ∧ j = a.edge.r) ∨ (i = a.edge.r ∧ j = a.edge.l)) := by
  have aux {u v : Fin m} (hu : u < v)
      (he : horizontal (a.travel t) u = horizontal (a.travel t) v) :
      t = a.mark ∧ u = a.edge.l ∧ v = a.edge.r := by
    obtain ⟨rfl, rfl⟩ : u = a.edge.l ∧ v = a.edge.r :=
      by_contra fun hn => (a.others_ordered t hu hn).ne he
    refine ⟨(a.progress_iff t).mp ?_, rfl, rfl⟩
    linarith [(a.slots t).1, (a.slots t).2.1]
  rcases lt_or_gt_of_ne h with h | h
  · obtain ⟨ht, hp⟩ := aux h e
    exact ⟨ht, Or.inl hp⟩
  · obtain ⟨ht, hu, hv⟩ := aux h e.symm
    exact ⟨ht, Or.inr ⟨hv, hu⟩⟩

theorem depth_order (a : Letter m) :
    (depth (a.travel a.mark) a.edge.r < depth (a.travel a.mark) a.edge.l ↔ a.over = true) := by
  rw [(a.slots _).2.2.1, (a.slots _).2.2.2]
  unfold mark progress
  cases h : a.over <;> simp
  · rw [ease_before (by norm_num)]
    linarith
  · rw [ease_after (by norm_num)]
    linarith

theorem local_formula (a : Letter m) (t : I) (h : |t.val - a.mark.val| < 1 / 8) :
    horizontal (a.travel t) a.edge.l = (a.edge.i + 1 / 2 : ℝ) + 2 * (t.val - a.mark.val) ∧
    horizontal (a.travel t) a.edge.r = (a.edge.i + 1 / 2 : ℝ) - 2 * (t.val - a.mark.val) := by
  rw [(a.slots _).1, (a.slots _).2.1]
  rw [abs_lt] at h
  unfold mark at *
  unfold progress
  cases ho : a.over <;> simp [ho] at h ⊢ <;>
    rw [ease_middle (by linarith) (by linarith)] <;> constructor <;> linarith

end Letter

end LeanK6.Divisibility.SpatialBraid
end

