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

public import LeanK6.Rigidity.AnnularTwists.Zones

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 130000
set_option synthInstance.maxSize 7800
set_option maxRecDepth 5600

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
open Filter Topology Metric Set
open ColoredDisk ColoredDisk.FramedLifts Endpoint
open scoped Classical unitInterval OnePoint

variable {U : Set TwoSphere} {a b Q : ℝ} {G : ℂ → ℂ}

structure Fixed (U : Set TwoSphere) (G : ℂ → ℂ) : Prop where
  regular : CompactDiffeo G
  fixed : ∀ z : ℂ, (z : TwoSphere) ∈ U → G z = z

namespace Fixed
open CompactDiffeo

theorem small (f : Fixed U G) (h : Zone U a b) (z : ℂ) (hz : ‖z‖ < a) :
    G z = z :=
  f.fixed z (connectedComponentIn_subset _ _ (h.near z hz))

theorem large (f : Fixed U G) (h : Zone U a b) (z : ℂ) (hz : b ≤ ‖z‖) :
    G z = z :=
  f.fixed z (connectedComponentIn_subset _ _ (h.farOut z hz))

theorem outside (f : Fixed U G) (h : Zone U a b) (t : I) (z : ℂ)
    (hz : b ≤ ‖z‖) : shrink G t z = z :=
  shrink_fixed (f.large h) t ((mul_le_of_le_one_left
    (h.positive.le.trans h.le) t.2.2).trans hz)

theorem bounds (f : Fixed U G) (h : Zone U a b) :
    ∃ Q : ℝ, 1 < Q ∧ ∀ z : ℂ, ‖G z‖ ≤ Q * ‖z‖ ∧ ‖z‖ ≤ Q * ‖G z‖ := by
  let Q := b / a + 1
  have hq : 1 < Q := lt_add_of_pos_left _
    (div_pos (h.positive.trans_le h.le) h.positive)
  have hq' : b ≤ Q * a := by
    unfold Q
    rw [add_mul,div_mul_cancel₀ b h.positive.ne',one_mul]
    exact le_add_of_nonneg_right h.positive.le
  refine ⟨Q,hq,fun z => ?_⟩
  by_cases e : G z = z
  · rw [e]
    exact ⟨le_mul_of_one_le_left (norm_nonneg _) hq.le,le_mul_of_one_le_left (norm_nonneg _) hq.le⟩
  have e' : G (G z) ≠ G z := fun eq => e (f.regular.bijective.injective eq)
  have aux {x y : ℂ} (hx : G x ≠ x) (hy : G y ≠ y) : ‖x‖ ≤ Q * ‖y‖ := by
    have small' : a ≤ ‖y‖ := le_of_not_gt (mt (f.small h y) hy)
    have large' : ‖x‖ ≤ b := le_of_not_gt (fun k => hx (f.large h x k.le))
    exact large'.trans (hq'.trans (mul_le_mul_of_nonneg_left small' (zero_le_one.trans hq.le)))
  exact ⟨aux e' e,aux e e'⟩

def InRange (Q r u : ℝ) : Prop := u ≤ Q * r ∧ r ≤ Q * u

theorem shrink_bounds (hq : 1 < Q) (h : ∀ z : ℂ, ‖G z‖ ≤ Q * ‖z‖ ∧ ‖z‖ ≤ Q * ‖G z‖)
    (t : I) (z : ℂ) : InRange Q ‖z‖ ‖shrink G t z‖ := by
  by_cases ht : t = 0
  · rw [ht,shrink_start,id_eq]
    exact ⟨le_mul_of_one_le_left (norm_nonneg _) hq.le,le_mul_of_one_le_left (norm_nonneg _) hq.le⟩
  let w := (t : ℝ)⁻¹ • z
  have e : ‖(t : ℝ)‖ * ‖w‖ = ‖z‖ := by
    rw [← norm_smul,show (t : ℝ) • w = z from smul_inv_smul₀ (unitInterval.coe_ne_zero.mpr ht) z]
  rw [shrink_scale G ht]
  change InRange Q ‖z‖ ‖(t : ℝ) • G w‖
  rw [norm_smul,← e]
  constructor
  · rw [mul_left_comm Q]
    exact mul_le_mul_of_nonneg_left (h w).1 (norm_nonneg _)
  · rw [mul_left_comm Q]
    exact mul_le_mul_of_nonneg_left (h w).2 (norm_nonneg _)

end Fixed

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
end
