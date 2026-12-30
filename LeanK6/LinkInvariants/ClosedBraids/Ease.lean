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
public import LeanK6.Rigidity.Cohomology.Geometry.GeoIdentification
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanK6.Divisibility.SpatialBraid

open LeanK6.ColoredSpheres.Braid LeanK6.PeriodMaps.Sphere.Geo

variable {m : ℕ}

open Real Set Sheet
open scoped unitInterval ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def ease (t : ℝ) : ℝ :=
  t * smoothTransition (4 * t) + (1 - t) * (1 - smoothTransition (4 * (1 - t)))

@[fun_prop] theorem smooth_ease : ContDiff ℝ ∞ ease := by unfold ease; fun_prop

theorem ease_before {t : ℝ} (h : t ≤ 0) : ease t = 0 := by
  rw [ease, smoothTransition.zero_of_nonpos (show 4 * t ≤ 0 by linarith),
    smoothTransition.one_of_one_le (by linarith)]
  ring

theorem ease_flip (t : ℝ) : ease (1 - t) = 1 - ease t := by
  unfold ease
  rw [sub_sub_cancel]
  ring

theorem ease_after {t : ℝ} (h : 1 ≤ t) : ease t = 1 := by
  have ht := ease_flip t
  rw [ease_before (by linarith)] at ht
  linarith

theorem ease_middle {t : ℝ} (hl : 1/4 ≤ t) (hr : t ≤ 3/4) : ease t = t := by
  rw [ease, smoothTransition.one_of_one_le (show 1 ≤ 4*t by linarith),
    smoothTransition.one_of_one_le (by linarith)]
  ring

theorem ease_left {t : ℝ} (ht : t ≤ 1/2) : 0 ≤ ease t ∧ (0 ≤ t → ease t ≤ t) := by
  rcases le_total t 0 with h | h
  · rw [ease_before h]
    exact ⟨le_rfl, id⟩
  rw [ease, smoothTransition.one_of_one_le (show 1 ≤ 4 * (1-t) by linarith),
      sub_self, mul_zero, add_zero]
  exact ⟨mul_nonneg h (smoothTransition.nonneg _),
    fun _ => mul_le_of_le_one_right h (smoothTransition.le_one _)⟩

theorem ease_mem (t : ℝ) : ease t ∈ unitInterval := by
  have l (s : ℝ) : 0 ≤ ease s := by
    rcases le_total s (1/2) with h | h
    · exact (ease_left h).1
    rcases le_total 1 s with hs | hs
    · rw [ease_after hs]; norm_num
    have e := (ease_left (show 1 - s ≤ 1/2 by linarith)).2 (sub_nonneg.mpr hs)
    rw [ease_flip] at e
    linarith
  have e := l (1 - t)
  rw [ease_flip] at e
  exact ⟨l t, by linarith⟩

theorem ease_half_iff (t : ℝ) : ease t = 1 / 2 ↔ t = 1 / 2 := by
  constructor
  · intro h
    have l {s : ℝ} (hs : ease s = 1 / 2) : 1/2 ≤ s := by
      by_contra! he
      rcases le_total s 0 with hn | hn
      · rw [ease_before hn] at hs; norm_num at hs
      · linarith [(ease_left he.le).2 hn]
    have r := l (s := 1-t) (by rw [ease_flip, h]; ring)
    linarith [l h]
  · rintro rfl
    exact ease_middle (by norm_num) (by norm_num)

def pace (t : I) : I := ⟨ease t.val, ease_mem _⟩

def depart {x : Conf m} {c : Sheet m} (h : x ∈ area c) : Path (origin m) x where
  toFun t := start h (pace t)
  source' := by
    rw [show pace 0 = 0 from Subtype.ext (ease_before le_rfl), Path.source]
  target' := by
    rw [show pace 1 = 1 from Subtype.ext (ease_after le_rfl), Path.target]
  continuous_toFun := (start h).continuous.comp
    ((smooth_ease.continuous.comp continuous_subtypeVal).subtype_mk _)

def downPath {x : Conf m} {c : Sheet m} (h : x ∈ area c) :
    Path (q (origin m)) (q x) := (depart h).map (full m).cont

theorem downInside {x : Conf m} {c : Sheet m} (h : x ∈ area c) :
    range (downPath h) ⊆ U c :=
  range_subset_iff.mpr fun t => ⟨_, lerp_mem (origin_mem c) h (pace t), rfl⟩

end LeanK6.Divisibility.SpatialBraid
end

