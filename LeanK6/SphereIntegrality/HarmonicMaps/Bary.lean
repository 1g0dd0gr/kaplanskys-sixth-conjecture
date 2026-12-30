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

public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Analysis.InnerProductSpace.Basic

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # Barycentres in spaces of nonpositive curvature

A space of nonpositive curvature is a metric space with midpoints which
satisfy the midpoint inequality. In a proper space the weighted sum of
the squares of the distances to finitely many points has a minimum, and a
convex function at the minimum is at most its average (`jensen`). -/
noncomputable section
namespace HarmonicMaps
open Finset Filter Topology

/-- Midpoints satisfying the squared-distance inequality. -/
class Hadamard (Y : Type*) [MetricSpace Y] where
  mid : Y → Y → Y
  cat : ∀ x y z, dist (mid x y) z^2 ≤ (dist x z^2+dist y z^2)/2-dist x y^2/4

export Hadamard (mid cat)

/-- Closed under midpoints. -/
def Conv {Y : Type*} [MetricSpace Y] [Hadamard Y] (C : Set Y) : Prop := ∀ x ∈ C, ∀ y ∈ C, mid x y ∈ C

/-- Convex on midpoints. -/
def ConvFun {Y : Type*} [MetricSpace Y] [Hadamard Y] (F : Y → ℝ) : Prop := ∀ x y, F (mid x y) ≤ (F x+F y)/2

section Product
variable {Y Z : Type*} [MetricSpace Y] [MetricSpace Z] [Hadamard Y] [Hadamard Z]

theorem prod_sq (p q : WithLp 2 (Y × Z)) : dist p q^2 = dist p.fst q.fst^2+dist p.snd q.snd^2 := by
  have h : dist p q = (dist p.fst q.fst^(2 : ENNReal).toReal+dist p.snd q.snd^(2 : ENNReal).toReal)^
      (1/(2 : ENNReal).toReal) := WithLp.prod_dist_eq_add (by norm_num) p q
  rw [h, ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.rpow_ofNat, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]

instance [ProperSpace Y] [ProperSpace Z] : ProperSpace (WithLp 2 (Y × Z)) := by
  refine AntilipschitzWith.properSpace (K := 1) (f := (WithLp.toLp 2 : Y × Z → WithLp 2 (Y × Z))) ?_
    (WithLp.prod_continuous_toLp 2 Y Z) (WithLp.toLp_surjective 2)
  refine AntilipschitzWith.of_le_mul_dist fun p q => ?_
  have h := prod_sq (WithLp.toLp 2 p) (WithLp.toLp 2 q)
  simp only [WithLp.toLp_fst, WithLp.toLp_snd] at h
  rw [NNReal.coe_one, one_mul, Prod.dist_eq]
  refine max_le ?_ ?_
  · exact abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (dist p.2 q.2)]) dist_nonneg |>.2
  · exact abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (dist p.1 q.1)]) dist_nonneg |>.2

instance : Hadamard (WithLp 2 (Y × Z)) where
  mid p q := WithLp.toLp 2 (mid p.fst q.fst, mid p.snd q.snd)
  cat p q r := by
    rw [prod_sq, prod_sq, prod_sq, prod_sq]
    have h₁ := cat p.fst q.fst r.fst
    have h₂ := cat p.snd q.snd r.snd
    simp only [WithLp.toLp_fst, WithLp.toLp_snd]
    linarith

instance {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] : Hadamard V where
  mid x y := (1/2 : ℝ) • (x+y)
  cat x y z := le_of_eq (by
    have e : (1/2 : ℝ) • (x+y)-z = (1/2 : ℝ) • ((x-z)+(y-z)) := by module
    have e' : x-y = (x-z)-(y-z) := by abel
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, dist_eq_norm, e, e', norm_smul, mul_pow]
    generalize x-z = p, y-z = q
    rw [norm_add_sq_real, norm_sub_sq_real, Real.norm_of_nonneg (by norm_num)]
    ring)
end Product

section Projection
variable {Y : Type*} [MetricSpace Y] [Hadamard Y]

/-- Points near `q` on the segment to `p`. -/
def near (q p : Y) : ℕ → Y
  | 0 => p
  | k+1 => mid q (near q p k)

theorem near_mem {C : Set Y} (hC : Conv C) {q p : Y} (hq : q ∈ C) (hp : p ∈ C) : ∀ k, near q p k ∈ C
  | 0 => hp
  | k+1 => hC q hq _ (near_mem hC hq hp k)

theorem mid_left (x y : Y) : dist x (mid x y) ≤ dist x y/2 := by
  have h := cat x y x
  rw [dist_self, dist_comm y x, dist_comm _ x] at h
  refine abs_le_of_sq_le_sq' (by nlinarith) (by positivity) |>.2

theorem mid_dist (x y : Y) : dist x (mid x y) = dist x y/2 := by
  refine le_antisymm (mid_left x y) ?_
  have h := cat x y y
  rw [dist_self] at h
  have h' : dist (mid x y) y ≤ dist x y/2 := abs_le_of_sq_le_sq' (by nlinarith) (by positivity) |>.2
  linarith [dist_triangle x (mid x y) y]

theorem near_dist (q p : Y) : ∀ k, dist q (near q p k) = dist q p*(1/2)^k
  | 0 => by simp [near]
  | k+1 => by rw [near, mid_dist, near_dist q p k, pow_succ]; ring

theorem near_sq (q p b : Y) : ∀ k, dist (near q p k) b^2 ≤
    (1-(1/2)^k)*dist q b^2+(1/2)^k*dist p b^2-(1/2)^k*(1-(1/2)^k)*dist q p^2
  | 0 => by simp [near]
  | k+1 => by
    have h := cat q (near q p k) b
    have ih := near_sq q p b k
    rw [near_dist] at h
    rw [near, pow_succ]
    refine h.trans ?_
    linear_combination ih/2

/-- The projection to a closed convex set makes an obtuse angle. -/
theorem obtuse {C : Set Y} (hC : Conv C) {q b : Y} (hq : q ∈ C) (least : ∀ p ∈ C, dist q b ≤ dist p b) {p : Y}
    (hp : p ∈ C) : dist q b^2+dist q p^2 ≤ dist p b^2 := by
  have step (k : ℕ) : dist q b^2+(1-(1/2)^k)*dist q p^2 ≤ dist p b^2 := by
    have h₁ := near_sq q p b k
    have h₂ := pow_le_pow_left₀ dist_nonneg (least _ (near_mem hC hq hp k)) 2
    have t : (0 : ℝ) < (1/2)^k := by positivity
    refine le_of_mul_le_mul_left ?_ t
    nlinarith
  have lim : Tendsto (fun k : ℕ => dist q b^2+(1-(1/2)^k)*dist q p^2) atTop (𝓝 (dist q b^2+(1-0)*dist q p^2)) :=
    (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1/2 : ℝ) < 1)).const_sub 1).mul_const _
      ).const_add _
  have := le_of_tendsto' lim step
  linarith

theorem exists_proj [ProperSpace Y] {C : Set Y} (cl : IsClosed C) (ne : C.Nonempty) (b : Y) :
    ∃ q ∈ C, ∀ p ∈ C, dist q b ≤ dist p b := by
  obtain ⟨q, hq, h⟩ := cl.exists_infDist_eq_dist ne b
  refine ⟨q, hq, fun p hp => ?_⟩
  rw [dist_comm, ← h, dist_comm]
  exact Metric.infDist_le_dist_of_mem hp
end Projection

section Bary
variable {Y : Type*} [MetricSpace Y] [Hadamard Y] {P : Type*} [Fintype P]

theorem mid_right (x y : Y) : dist y (mid x y) ≤ dist x y/2 := by
  have h := cat x y y
  rw [dist_self, dist_comm _ y] at h
  exact abs_le_of_sq_le_sq' (by nlinarith) (by positivity) |>.2

theorem mid_move_right (x y y' : Y) : dist (mid x y) (mid x y') ≤ dist y y'/2 := by
  have h₁ := cat x y (mid x y')
  have h₂ := cat x y' y
  have h₃ := pow_le_pow_left₀ dist_nonneg (mid_left x y') 2
  rw [dist_comm _ y, dist_comm y' y] at h₂
  exact abs_le_of_sq_le_sq' (by nlinarith) (by positivity) |>.2

theorem mid_move_left (x x' y : Y) : dist (mid x y) (mid x' y) ≤ dist x x'/2 := by
  have h₁ := cat x y (mid x' y)
  have h₂ := cat x' y x
  have h₃ := pow_le_pow_left₀ dist_nonneg (mid_right x' y) 2
  rw [dist_comm _ x, dist_comm y x, dist_comm x' x] at h₂
  exact abs_le_of_sq_le_sq' (by nlinarith) (by positivity) |>.2

theorem mid_dist_mid (x x' y y' : Y) : dist (mid x y) (mid x' y') ≤ (dist x x'+dist y y')/2 := by
  linarith [dist_triangle (mid x y) (mid x' y) (mid x' y'), mid_move_left x x' y, mid_move_right x' y y']

end Bary
end HarmonicMaps
