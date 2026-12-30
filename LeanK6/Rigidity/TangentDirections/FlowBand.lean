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

public import LeanK6.Rigidity.TangentDirections.FlowSheet

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 8400
set_option maxRecDepth 4700

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open Set
open scoped Classical unitInterval ContDiff

namespace FramedMotion
open Topology Filter

namespace PlaneFlow

def shiftX (F : ℝ → ℂ → ℂ) (B t y : ℝ) : ℝ := (F t (xy B y)).re - B

def rise (F : ℝ → ℂ → ℂ) (B t y : ℝ) : ℝ := (F t (xy B y)).im

structure Band (f : ℂ ≃ₜ ℂ) (R B : ℝ) (F : ℝ → ℂ → ℂ) : Prop where
  disk : Disk f R
  edge : R < B
  smooth : ContDiff ℝ ∞ (fun q : ℝ × ℂ => F q.1 q.2)
  regular : ∀ t, PlaneRegular (F t)
  first : ∀ z, F 0 z = z
  last : ∀ z, F 1 z = f z
  left : ∀ t z, z.re < -R → F t z = z
  side : ∀ t z, R < |z.im| → F t z = z
  tail : ∀ t ∈ Icc (0:ℝ) 1, ∀ z : ℂ, B ≤ z.re →
    F t z = xy (z.re + shiftX F B t z.im) (rise F B t z.im)

namespace Field

variable {f : ℂ ≃ₜ ℂ} {R : ℝ} {X : ℝ × ℂ → ℂ} (h : Field f R X)

theorem uniform_escape :
    ∃ B > R, ∀ t ∈ Icc (0:ℝ) 1, ∀ y, R < (h.sheet t (xy B y)).re := by
  let U := fun s : ℝ => {q : ℝ × ℝ | R < (h.uniform.run q.1 (xy (-R-1) q.2) s).re}
  have o (s) : IsOpen (U s) := isOpen_lt continuous_const
    (h.uniform.eval_smooth.continuous.comp (continuous_fst.prodMk
      (continuous_const.prodMk (xy_smooth contDiff_const contDiff_snd).continuous))).re
  have m : Monotone U := by
    intro a b l q u
    exact h.later_bound q.1 _ u l
  have k : IsCompact (Icc (0:ℝ) 1 ×ˢ Icc (-R) R) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨s,hs⟩ := k.elim_directed_cover U o (by
    intro q _
    obtain ⟨s,_,e⟩ := h.escape q.1 (z := xy (-R-1) q.2) (by simp)
    exact mem_iUnion.mpr ⟨s,e⟩) (fun a b => ⟨max a b,m (le_max_left _ _),m (le_max_right _ _)⟩)
  let B := max s (R+1)
  have d : R < B := (lt_add_one _).trans_le (le_max_right _ _)
  refine ⟨B,d,fun t ht y => ?_⟩
  rcases le_or_gt |y| R with hy|hy
  · rw [sheet,im_xy,re_xy]
    have hr := h.disk.positive
    exact h.later_bound t _ (hs (show (t,y) ∈ Icc (0:ℝ) 1 ×ˢ Icc (-R) R from
      ⟨ht,abs_le.mp hy⟩)) ((le_max_left s (R+1)).trans (le_add_of_nonneg_right (by linarith)))
  rwa [h.sheet_side _ (by rwa [im_xy]),re_xy]

theorem exists_band : ∃ B, Band f R B h.sheet := by
  obtain ⟨B,hB,e⟩ := h.uniform_escape
  refine ⟨B,h.disk,hB,h.sheet_smooth,h.sheet_regular,h.sheet_first,h.sheet_last,
    fun t z => h.sheet_left t,fun t z => h.sheet_side t,fun t ht z hz => ?_⟩
  have u := e t ht z.im
  rw [sheet,im_xy,re_xy] at u
  have l : h.sheet t z = h.sheet t (xy B z.im) + (z.re - B : ℝ) := by
    rw [sheet,sheet,im_xy,re_xy,h.later _ _ u (add_le_add_left hz _),
      add_sub_add_right_eq_sub]
  rw [l]
  apply Complex.ext <;> simp [rise,shiftX]; ring

end Field

end PlaneFlow

end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
