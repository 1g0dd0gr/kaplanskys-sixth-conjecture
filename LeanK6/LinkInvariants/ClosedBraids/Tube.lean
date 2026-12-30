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
public import LeanK6.LinkInvariants.ClosedBraids.Events
public import LeanK6.LinkInvariants.SmoothApproximation.Sphere
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanK6.Divisibility.SpatialBraid

open LeanK6.ColoredSpheres.Braid LeanK6.PeriodMaps.Sphere.Geo

variable {m : ℕ}

open LeanK6.Divisibility.LinkApprox Function Topology
open scoped unitInterval

abbrev Turn := AddCircle (1 : ℝ)

def plane (v : E3) : ℂ := ⟨v 0, v 1⟩

def polar (p : Turn × ℂ) : ℂ := (Real.exp p.2.re : ℂ) * p.1.toCircle

def tube (p : Turn × ℂ) : E3 := WithLp.toLp 2 ![(polar p).re, (polar p).im, p.2.im]

@[simp] theorem plane_tube (p : Turn × ℂ) : plane (tube p) = polar p := rfl

@[simp] theorem height_tube (p : Turn × ℂ) : tube p 2 = p.2.im := rfl

@[simp] theorem radius_tube (p : Turn × ℂ) : ‖plane (tube p)‖ = Real.exp p.2.re := by
  simp [polar]

theorem off_axis (p : Turn × ℂ) : plane (tube p) ≠ 0 := by
  rw [← norm_ne_zero_iff, radius_tube]
  exact (Real.exp_pos _).ne'

theorem complex_continuous {D : Type*} [TopologicalSpace D] {f g : D → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun t => (⟨f t, g t⟩ : ℂ)) := by
  have he : (fun t => (⟨f t, g t⟩ : ℂ)) = (fun t => (f t : ℂ) + g t * Complex.I) := by
    funext t
    exact (Complex.re_add_im _).symm
  rw [he]
  fun_prop

@[fun_prop] theorem continuous_plane : Continuous plane := by
  unfold plane
  apply complex_continuous <;> fun_prop

@[fun_prop] theorem continuous_polar : Continuous polar := by
  unfold polar
  fun_prop

@[fun_prop] theorem continuous_tube : Continuous tube := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i <;> simp <;> fun_prop

abbrev OffAxis := {v : E3 // plane v ≠ 0}

def direction (v : OffAxis) : Circle :=
  ⟨plane v.val / (‖plane v.val‖ : ℂ), by
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _)]
    exact div_self (norm_ne_zero_iff.mpr v.property)⟩

def unwind (v : OffAxis) : Turn × ℂ :=
  ⟨(AddCircle.homeomorphCircle one_ne_zero).symm (direction v),
    ⟨Real.log ‖plane v.val‖, v.val 2⟩⟩

def around (p : Turn × ℂ) : OffAxis := ⟨tube p, off_axis p⟩

@[fun_prop] theorem continuous_direction : Continuous direction := by
  apply Continuous.subtype_mk
  exact (continuous_plane.comp continuous_subtypeVal).div
    (by fun_prop) (fun v => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr v.property))

@[fun_prop] theorem continuous_unwind : Continuous unwind := by
  have hn (v : OffAxis) : ‖plane v.val‖ ≠ 0 := norm_ne_zero_iff.mpr v.property
  unfold unwind
  refine ((AddCircle.homeomorphCircle _).symm.continuous.comp continuous_direction).prodMk ?_
  apply complex_continuous <;> fun_prop (disch := exact hn _)

theorem direction_around (p : Turn × ℂ) : direction (around p) = p.1.toCircle := by
  apply Subtype.ext
  change plane (tube p) / (‖plane (tube p)‖ : ℂ) = _
  rw [radius_tube, plane_tube, polar, mul_comm, mul_div_cancel_right₀]
  exact Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'

@[simp] theorem unwind_around : LeftInverse unwind around := by
  intro p
  apply Prod.ext
  · rw [unwind, direction_around, ← AddCircle.homeomorphCircle_apply one_ne_zero]
    exact (AddCircle.homeomorphCircle _).symm_apply_apply _
  · apply Complex.ext
    · change Real.log ‖plane (tube p)‖ = p.2.re
      rw [radius_tube, Real.log_exp]
    · rfl

theorem tube_embedding : IsEmbedding tube :=
  IsEmbedding.subtypeVal.comp (IsEmbedding.of_leftInverse unwind_around
    continuous_unwind (continuous_tube.subtype_mk _))

theorem tube_injective : Injective tube := tube_embedding.injective

theorem turn_eq_iff {s t : ℝ} : (s : Turn) = (t : Turn) ↔ ∃ k : ℤ, s = t + k := by
  refine ⟨fun h => ?_, circle_coe_eq⟩
  have he : ((s - t : ℝ) : Turn) = 0 := by rw [AddCircle.coe_sub, h, sub_self]
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff _).mp he
  rw [zsmul_eq_mul, mul_one] at hk
  exact ⟨k, by linarith⟩

def strandPoint {g : Perm m} (b : Travel g) (t : I) (i : Fin m) : E3 :=
  tube ((t.val : Turn), (b t).val i)

theorem strandPoint_seam {g : Perm m} (b : Travel g) (i : Fin m) :
    strandPoint b 1 i = strandPoint b 0 (g i) := by
  unfold strandPoint
  rw [b.target, b.source]
  have e : ((1 : I).val : Turn) = ((0 : I).val : Turn) :=
    turn_eq_iff.mpr ⟨1, by norm_num⟩
  rw [e]
  rfl

theorem strandPoint_radius {g : Perm m} (b : Travel g) (t : I) (i : Fin m) :
    ‖plane (strandPoint b t i)‖ = Real.exp (horizontal (b t) i) := radius_tube _

theorem strandPoint_height {g : Perm m} (b : Travel g) (t : I) (i : Fin m) :
    strandPoint b t i 2 = depth (b t) i := rfl

theorem strandPoint_projection {g : Perm m} (b : Travel g) (t : I) (i j : Fin m) :
    plane (strandPoint b t i) = plane (strandPoint b t j) ↔
      horizontal (b t) i = horizontal (b t) j := by
  constructor
  · intro h
    apply Real.exp_injective
    rw [← strandPoint_radius, ← strandPoint_radius, h]
  · intro h
    change (Real.exp (horizontal (b t) i) : ℂ) * (AddCircle.toCircle (t.val : Turn) : ℂ) =
      (Real.exp (horizontal (b t) j) : ℂ) * (AddCircle.toCircle (t.val : Turn) : ℂ)
    rw [h]

theorem Crossing.physical {g : Perm m} {b : Travel g} {e : Event m} (h : Crossing b e) :
    plane (strandPoint b e.time e.left) = plane (strandPoint b e.time e.right) ∧
    (strandPoint b e.time e.right 2 < strandPoint b e.time e.left 2 ↔ e.letter.over = true) :=
  ⟨(strandPoint_projection _ _ _ _).mpr (h.tie.1.trans h.tie.2.symm), h.sign⟩

end LeanK6.Divisibility.SpatialBraid
end

