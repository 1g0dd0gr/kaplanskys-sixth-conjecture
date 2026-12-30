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

public import LeanK6.Rigidity.Cohomology.Geometry.SNCCover
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
public import Mathlib.Analysis.Normed.Module.Connected

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Local connectedness off the coordinate hyperplanes in a finite polydisk. -/

namespace LeanK6.PeriodMaps.Sphere.Geo.SNC
open Set Metric OpenPartialHomeomorph

/-- Pulling back the origin along the parametrization of a ball removes at most
one point of the complex plane, even when the ball is not centered at zero. -/
private theorem connected_punctured_ball (z : ℂ) {r : ℝ} (hr : 0 < r) :
    IsConnected (ball z r ∩ {(0 : ℂ)}ᶜ) := by
  let e : OpenPartialHomeomorph ℂ ℂ := univBall z r
  have es : e.source = univ := univBall_source z r
  have hinj : Function.Injective e := by
    rw [← Set.injOn_univ, ← es]
    exact e.injOn
  have er : range e = ball z r := by
    rw [← image_univ, ← es, e.image_source_eq_target]
    exact univBall_target z hr
  have hs : (e ⁻¹' {(0 : ℂ)}).Countable :=
    (subsingleton_singleton.preimage hinj).countable
  have hd : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    exact Nat.one_lt_ofNat
  rw [← er, ← image_preimage_eq_range_inter, preimage_compl]
  exact (hs.isConnected_compl_of_one_lt_rank hd).image e (continuous_univBall z r).continuousOn

/-- Refine one disk neighborhood using a ball contained in its open image in ℂ. -/
private theorem disk_neighborhood {U : Set Disk} (hU : IsOpen U) {z : Disk} (hz : z ∈ U) :
    ∃ V : Set Disk, IsOpen V ∧ z ∈ V ∧ V ⊆ U ∧ IsConnected (V ∩ {w | w.val ≠ 0}) := by
  have hopen : IsOpenMap (Subtype.val : Disk → ℂ) := (window_open false).isOpenMap_subtype_val
  obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.mp (hopen U hU) z.val (mem_image_of_mem _ hz)
  refine ⟨Subtype.val ⁻¹' ball z.val r, isOpen_ball.preimage continuous_subtype_val,
    mem_ball_self hr, ?_, ?_⟩
  · exact (preimage_mono hs).trans (preimage_image_eq U Subtype.val_injective).subset
  · exact (connected_punctured_ball z.val hr).preimage_of_isOpenMap Subtype.val_injective
      hopen (inter_subset_left.trans (hs.trans (image_subset_range _ _)))

/-- Every neighborhood in a finite polydisk contains an open box about the
given point whose complement of the coordinate hyperplanes is nonempty and
preconnected. The product argument also covers the empty index type. -/
theorem filled (J : Type) [Fintype J] :
    ∀ (O : Set (Poly J false)), IsOpen O → ∀ x ∈ O,
      ∃ V : Set (Poly J false), IsOpen V ∧ x ∈ V ∧ V ⊆ O ∧
        (V ∩ {y | ∀ i, (y i).val ≠ 0}).Nonempty ∧
        IsPreconnected (V ∩ {y | ∀ i, (y i).val ≠ 0}) := by
  intro O hO x hx
  obtain ⟨U, hU, hsub⟩ := isOpen_pi_iff'.mp hO x hx
  choose V hVo hxV hVU hVc using fun i => disk_neighborhood (hU i).1 (hU i).2
  refine ⟨univ.pi V, isOpen_set_pi finite_univ (fun i _ => hVo i),
    fun i _ => hxV i, (pi_mono fun i _ => hVU i).trans hsub, ?_⟩
  change IsConnected (univ.pi V ∩ {y : Poly J false | ∀ i, (y i).val ≠ 0})
  have box : univ.pi V ∩ {y : Poly J false | ∀ i, (y i).val ≠ 0} =
      univ.pi (fun i => V i ∩ {w | w.val ≠ 0}) := by
    ext y
    simp only [mem_inter_iff, mem_univ_pi, mem_setOf_eq, forall_and]
  rw [box]
  exact isConnected_univ_pi.mpr hVc

end LeanK6.PeriodMaps.Sphere.Geo.SNC
