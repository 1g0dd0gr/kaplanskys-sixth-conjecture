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

public import LeanK6.Rigidity.Cohomology.Geometry.SNCWindow

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Cofinal boxes at the common zero of the normal coordinates (§4.6, line 824). -/

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SNC

open Set Metric

/-- Retain the tangential coordinate and forget the disk bounds. -/
def ambient (J : Type) (F : Type*) : Poly J false × F → (J → ℂ) × F :=
  fun w => (fun i => (w.1 i).val, w.2)

/-- The common zero locus of all normal coordinates. -/
def center (J : Type) (F : Type*) : Set (Poly J false × F) :=
  {w | (ambient J F w).1 = 0}

/-- The given polydisk power map with the tangential factor fixed. -/
def powerBox (J : Type) (r : ℕ) [NeZero r] (F : Type*) :
    Poly J false × F → Poly J false × F :=
  Prod.map (diskPower J r) id

theorem ambient_isOpenEmbedding (J : Type) [Finite J] (F : Type*) [TopologicalSpace F] :
    Topology.IsOpenEmbedding (ambient J F) :=
  ((polyWindow_open J false).isOpenEmbedding_subtypeVal.comp
    (polyWindowHomeo J false).isOpenEmbedding).prodMap
      (Topology.IsOpenEmbedding.id (X := F))

/-- A box of normal radius `a ^ r` pulls back to a box of radius `a`.
The tangential ball is unchanged, and the puncture removes the common zero. -/
theorem center_box_image (J : Type) [Fintype J] (r : ℕ) [NeZero r]
    (F : Type*) [PseudoMetricSpace F] (y : F) {a : ℝ} (ha : 0 < a) (ha1 : a < 1) (b : ℝ) :
    ambient J F '' (powerBox J r F ⁻¹'
      ((ambient J F ⁻¹' (ball (0 : J → ℂ) (a ^ r) ×ˢ ball y b)) \ center J F)) =
      (ball (0 : J → ℂ) a \ {0}) ×ˢ ball y b := by
  have pull : powerBox J r F ⁻¹'
      ((ambient J F ⁻¹' (ball (0 : J → ℂ) (a ^ r) ×ˢ ball y b)) \ center J F) =
      ambient J F ⁻¹' ((ball (0 : J → ℂ) a \ {0}) ×ˢ ball y b) := by
    ext w
    have hball : (ambient J F (powerBox J r F w)).1 ∈ ball (0 : J → ℂ) (a ^ r) ↔
        (ambient J F w).1 ∈ ball (0 : J → ℂ) a := by
      rw [mem_ball, mem_ball, dist_zero_right, dist_zero_right,
        pi_norm_lt_iff (pow_pos ha r), pi_norm_lt_iff ha]
      refine forall_congr' fun i => ?_
      change ‖(w.1 i).val ^ r‖ < a ^ r ↔ ‖(w.1 i).val‖ < a
      rw [norm_pow, pow_lt_pow_iff_left₀ (norm_nonneg _) ha.le (NeZero.ne r)]
    have hzero : powerBox J r F w ∈ center J F ↔ (ambient J F w).1 = 0 := by
      change (fun i => (w.1 i).val ^ r) = (0 : J → ℂ) ↔
        (fun i => (w.1 i).val) = (0 : J → ℂ)
      simp only [funext_iff, Pi.zero_apply, pow_eq_zero_iff (NeZero.ne r)]
    simp only [mem_preimage, mem_diff, mem_prod, mem_singleton_iff, hball, hzero]
    exact and_right_comm
  rw [pull]
  apply image_preimage_eq_of_subset
  -- The whole upstairs ball lies in the polydisk since its radius is less than one.
  intro p hp
  have hnorm : ‖p.1‖ < a := by
    simpa only [mem_ball, dist_zero_right] using hp.1.1
  have hcoord (i : J) : p.1 i ∈ window false :=
    ⟨(norm_le_pi_norm p.1 i).trans_lt (hnorm.trans ha1), fun h => Bool.noConfusion h⟩
  exact ⟨(fun i => ⟨p.1 i, hcoord i⟩, p.2), rfl⟩

/-- Every open neighborhood of a center point contains such a downstairs box. -/
theorem center_boxes (J : Type) [Fintype J] [Nonempty J] (r : ℕ) [NeZero r]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (O : Set (Poly J false × F)) (hO : IsOpen O)
    (z : Poly J false × F) (hz : z ∈ O ∩ center J F) :
    ∃ W : Set (Poly J false × F), IsOpen W ∧ z ∈ W ∧ W ⊆ O ∧
      ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
        ambient J F '' (powerBox J r F ⁻¹' (W \ center J F)) =
          (ball (0 : J → ℂ) a \ {0}) ×ˢ ball z.2 b := by
  have he := ambient_isOpenEmbedding J F
  have hz' : ambient J F z = (0, z.2) := Prod.ext hz.2 rfl
  have hmem : (0, z.2) ∈ ambient J F '' O := ⟨z, hz.1, hz'⟩
  obtain ⟨b, hb, hsub⟩ := Metric.isOpen_iff.mp (he.isOpenMap O hO) _ hmem
  rw [← ball_prod_same] at hsub
  obtain ⟨a, ha, hsmall⟩ := exists_between (lt_min hb zero_lt_one)
  obtain ⟨hab, ha1⟩ := lt_min_iff.mp hsmall
  have har : a ^ r ≤ b :=
    (pow_le_of_le_one ha.le ha1.le (NeZero.ne r)).trans hab.le
  refine ⟨ambient J F ⁻¹' (ball (0 : J → ℂ) (a ^ r) ×ˢ ball z.2 b),
    (isOpen_ball.prod isOpen_ball).preimage he.continuous, ?_, ?_,
    a, b, ha, hb, center_box_image J r F z.2 ha ha1 b⟩
  · rw [mem_preimage, hz']
    exact ⟨mem_ball_self (pow_pos ha r), mem_ball_self hb⟩
  · exact (preimage_mono ((prod_mono_left (ball_subset_ball har)).trans hsub)).trans
      (preimage_image_eq O he.injective).subset

end LeanK6.PeriodMaps.Sphere.Geo.SNC
end
