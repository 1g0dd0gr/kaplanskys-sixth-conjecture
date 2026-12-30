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

public import LeanK6.LinkInvariants.FramingMotion.Tilt

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LeanK6.Divisibility.FramingMotion
open LeanK6.Divisibility.LinkApprox LeanK6.Divisibility.Framing Set Function

structure Motion (D W : unitInterval → ℝ → E3) : Prop where
  direction : Continuous (uncurry D)
  field : Continuous (uncurry W)
  periodic : ∀ u, Periodic (D u) 1
  field_periodic : ∀ u, Periodic (W u) 1
  transverse : ∀ u t, LinearIndependent ℝ ![D u t, W u t]

variable {n : ℕ} [NeZero n] {v v₀ v₁ : Fin n → E3} {c : ℝ → ℝ}

theorem gauge_winding (hr : ProjectedRegular v) (hv : NoFlat v)
    {W : ℝ → E3} (hw : TransverseField (roundedDirection v) W)
    (hc : Continuous c) (hg : ∀ t, Admissible c (roundedDirection v t)) :
    HasWinding (fun t => gauge c (roundedDirection v t) (W t))
      (correction (roundedDirection v) W + ∑ k, turn v k) := by
  have h := hasWinding_mul (hr.direction.hasWinding hw) (hasWinding_cutLoop hr hv hc hg)
  unfold normalLoop cutLoop at h
  simp only [normalCoord_mul_cut (hr.direction.nonvertical _)] at h
  exact h

variable {D W : unitInterval → ℝ → E3} {s r : unitInterval}

theorem Motion.at_time (h : Motion D W) (u : unitInterval) : TransverseField (D u) (W u) :=
  ⟨h.field.comp (continuous_const.prodMk continuous_id),h.field_periodic u,h.transverse u⟩

theorem Motion.gauge_constant (h : Motion D W) (hc : Continuous c)
    (hg : ∀ u t, Admissible c (D u t)) :
    ∃ j : ℤ, ∀ u, HasWinding (fun t => gauge c (D u t) (W u t)) j := by
  refine winding_homotopy (Z := fun u t => gauge c (D u t) (W u t))
    (continuous_gauge hc h.direction h.field (fun p => (h.transverse p.1 p.2).ne_zero 0))
    (fun u t => ?_) (fun u t => gauge_ne_zero (h.transverse u t) (hg u t))
  simp only [h.periodic u t, h.field_periodic u t]

theorem Motion.correction_change (h : Motion D W) (hc : Continuous c)
    (hg : ∀ u t, Admissible c (D u t))
    (e₀ : D s = roundedDirection v₀) (e₁ : D r = roundedDirection v₁)
    (hr₀ : ProjectedRegular v₀) (hr₁ : ProjectedRegular v₁)
    (hf₀ : NoFlat v₀) (hf₁ : NoFlat v₁) :
    correction (roundedDirection v₁) (W r) - correction (roundedDirection v₀) (W s) =
      ∑ k, (turn v₀ k - turn v₁ k) := by
  obtain ⟨j,hj⟩ := h.gauge_constant hc hg
  have hi {u : unitInterval} {v : Fin n → E3} (e : D u = roundedDirection v)
      (hr : ProjectedRegular v) (hf : NoFlat v) :
      correction (roundedDirection v) (W u) + ∑ k, turn v k = j := by
    have hw := h.at_time u
    have hu := hj u
    have hm := hg u
    rw [e] at hw hu hm
    exact (gauge_winding hr hf hw hc hm).unique hu
  rw [Finset.sum_sub_distrib]
  have h₀ := hi e₀ hr₀ hf₀
  have h₁ := hi e₁ hr₁ hf₁
  omega

theorem Motion.change_avoiding_x (h : Motion D W)
    (ha : ∀ u t, D u t 1 = 0 → D u t 2 ≠ 0)
    (e₀ : D s = roundedDirection v₀) (e₁ : D r = roundedDirection v₁)
    (hr₀ : ProjectedRegular v₀) (hr₁ : ProjectedRegular v₁)
    (hf₀ : NoFlat v₀) (hf₁ : NoFlat v₁) :
    correction (roundedDirection v₁) (W r) - correction (roundedDirection v₀) (W s) =
      ∑ k, (turn v₀ k - turn v₁ k) :=
  h.correction_change continuous_const (fun u t => Admissible.zero (ha u t))
    e₀ e₁ hr₀ hr₁ hf₀ hf₁

theorem Motion.change_fixed_yz (h : Motion D W)
    (hy : ∀ u t, D u t 1 = D s t 1) (hz : ∀ u t, D u t 2 = D s t 2)
    (e₀ : D s = roundedDirection v₀) (e₁ : D r = roundedDirection v₁)
    (hr₀ : ProjectedRegular v₀) (hr₁ : ProjectedRegular v₁)
    (hf₀ : NoFlat v₀) (hf₁ : NoFlat v₁) :
    correction (roundedDirection v₁) (W r) - correction (roundedDirection v₀) (W s) =
      ∑ k, (turn v₀ k - turn v₁ k) := by
  apply h.correction_change (continuous_tilt v₀) _ e₀ e₁ hr₀ hr₁ hf₀ hf₁
  intro u t
  apply Admissible.congr (admissible_tilt hf₀ t)
  · rw [hy u t,e₀]
  · rw [hz u t,e₀]

end LeanK6.Divisibility.FramingMotion
