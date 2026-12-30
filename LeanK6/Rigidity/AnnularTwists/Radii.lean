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

public import LeanK6.Rigidity.AnnularTwists.Exterior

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

variable {m : ℕ}

structure Scale (S : Finset (Fin m)) (a b Q : ℝ) (r : Fin m → ℝ) : Prop where
  pos : ∀ i, 0 < r i
  inside : ∀ i ∈ S, r i < a
  outside : ∀ i ∉ S, b < r i
  gap : ∀ i j, i ≠ j → Q^2 * r i < r j ∨ Q^2 * r j < r i

theorem exists_scale (S : Finset (Fin m)) {a b Q : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hq : 1 < Q) : ∃ r : Fin m → ℝ, Scale S a b Q r := by
  let L := Q^2 + 1
  have hQ : 0 < Q := zero_lt_one.trans hq
  have l : 1 < L := lt_add_of_pos_left _ (sq_pos_of_pos hQ)
  have l0 := zero_lt_one.trans l
  have g : Q^2 < L := lt_add_one _
  let X := a / L^m
  let Y := b + L*a
  have x : 0 < X := div_pos ha (pow_pos l0 _)
  have y : 0 < Y := add_pos hb (mul_pos l0 ha)
  let f (c : ℝ) (i : Fin m) := c * L^i.val
  have pos (c : ℝ) (hc : 0 < c) (i : Fin m) : 0 < f c i := mul_pos hc (pow_pos l0 _)
  have small (i : Fin m) : f X i < a :=
    calc
      _ < X * L^m := mul_lt_mul_of_pos_left (pow_lt_pow_right₀ l i.isLt) x
      _ = a := div_mul_cancel₀ _ (pow_ne_zero _ l0.ne')
  have big (i : Fin m) : Y ≤ f Y i := le_mul_of_one_le_right y.le (one_le_pow₀ l.le)
  have split (i j : Fin m) : Q^2 * f X i < f Y j :=
    calc
      _ < L * a := (mul_lt_mul_of_pos_left (small i) (sq_pos_of_pos hQ)).trans
        (mul_lt_mul_of_pos_right g ha)
      _ < Y := lt_add_of_pos_left _ hb
      _ ≤ _ := big j
  have step (c : ℝ) (hc : 0 < c) (i j : Fin m) (hij : i < j) :
      Q^2 * f c i < f c j :=
    calc
      _ < L * f c i := mul_lt_mul_of_pos_right g (pos c hc i)
      _ = c * L^(i.val+1) := by rw [pow_succ,← mul_assoc c]; exact mul_comm L (f c i)
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ l.le hij) hc.le
  refine ⟨fun i => if i ∈ S then f X i else f Y i,?_,?_,?_,?_⟩
  · intro i
    split_ifs
    · exact pos X x i
    · exact pos Y y i
  · intro i hi
    rw [ite_eq_left hi]
    exact small i
  · intro i hi
    rw [ite_eq_right hi]
    exact (lt_add_of_pos_right b (mul_pos l0 ha)).trans_le (big i)
  intro i j hij
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp only [hi,hj,ite_true,ite_false]
  · exact (lt_or_gt_of_ne hij).imp (step X x i j) (step X x j i)
  · exact .inl (split i j)
  · exact .inr (split j i)
  · exact (lt_or_gt_of_ne hij).imp (step Y y i j) (step Y y j i)


variable {S : Finset (Fin m)} {a b Q : ℝ} {r : Fin m → ℝ}

theorem Scale.inj (hr : Scale S a b Q r) (hq : 1 < Q) : Function.Injective r := by
  have h (i : Fin m) : r i ≤ Q^2 * r i := le_mul_of_one_le_left (hr.pos i).le
    (one_le_pow₀ hq.le)
  intro i j e
  by_contra hn
  rcases hr.gap i j hn with h'|h'
  · exact (h i).not_gt (h'.trans_eq e.symm)
  · exact (h j).not_gt (h'.trans_eq e)

def Scale.conf (hr : Scale S a b Q r) (hq : 1 < Q) : Conf m :=
  ⟨fun i => (r i : ℂ),Complex.ofReal_injective.comp (hr.inj hq)⟩

theorem Scale.abs_val (hr : Scale S a b Q r) (hq : 1 < Q) (i : Fin m) :
    ‖(hr.conf hq).val i‖ = r i :=
  (Complex.norm_real (r i)).trans (Real.norm_of_nonneg (hr.pos i).le)

theorem Scale.regions (hr : Scale S a b Q r) (hq : 1 < Q) (hab : a ≤ b) (i : Fin m) :
    (hr.conf hq).val i ∈ Rotate.regions S 0 a i := by
  rw [Rotate.regions]
  by_cases h : i ∈ S
  · rw [ite_eq_left h,mem_ball_zero_iff,hr.abs_val]
    exact hr.inside i h
  rw [ite_eq_right h,Rotate.exterior,mem_ofPred_eq,sub_zero,hr.abs_val]
  exact hab.trans_lt (hr.outside i h)

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
end
