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

public import LeanK6.LinkInvariants.DiagramRefinement.Index

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4200

namespace LeanK6.Divisibility.Refinement
open LinkPosition Slabs Set Filter Topology
open scoped Classical
variable {V : Type*} {σ : Equiv.Perm V} {x y z X Y Z : V → ℝ}
    {i j k v : V} {a b c t u h : ℝ}

open LinkApprox Framing Spatial LeanK6.Statements.Links
variable {C E : Type*} {n m : ℕ} [NeZero n] [NeZero m]
    {k : Fin n} {j : Fin m} {r : ℝ}

theorem cover_time (n : ℕ) [NeZero n] (ht : t ∈ Ico (0 : ℝ) 1) :
    ∃ k : Fin n, ∃ r ∈ Ico (0 : ℝ) 1, t = (k.val + r) / n := by
  have p : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have u : ⌊(n : ℝ) * t⌋ < (n : ℤ) :=
    Int.floor_lt.mpr (by rw [Int.cast_natCast]; nlinarith [ht.2])
  have l : 0 ≤ ⌊(n : ℝ) * t⌋ := Int.floor_nonneg.mpr (mul_nonneg p.le ht.1)
  refine ⟨⟨_,show ⌊(n : ℝ)*t⌋.toNat < n by omega⟩,Int.fract (n*t),
    ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩,?_⟩
  change t = ((⌊(n : ℝ)*t⌋.toNat : ℝ) + Int.fract (n*t)) / n
  rw [← Int.cast_natCast,Int.toNat_of_nonneg l]
  rw [add_comm,Int.fract_add_floor,mul_div_cancel_left₀ _ p.ne']

theorem periodic_check {E : Type*} {f g : ℝ → E}
    (p : Function.Periodic f 1) (q : Function.Periodic g 1)
    (h : ∀ k : Fin n, ∀ j : Fin m, ∀ r ∈ Ico (0 : ℝ) 1,
      f (((joint k j).val + r) / ((n*m : ℕ) : ℝ)) = g (((joint k j).val + r) / ((n*m : ℕ) : ℝ))) :
    f = g := by
  funext t
  rw [← periodic_fract p,← periodic_fract q]
  obtain ⟨i,r,a,e⟩ := cover_time (n*m) (t:=Int.fract t) ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩
  obtain ⟨⟨k,j⟩,rfl⟩ := finProdFinEquiv.surjective i
  rw [e]
  exact h k j r a

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

def divide (v : Fin n → E) (m : ℕ) := samplesFin (polygonFin v) (n*m)

theorem divide_joint (v : Fin n → E) (k : Fin n) (j : Fin m) :
    divide v m (joint k j) = blend (v k) (v (k+1)) (ratio j 0) := by
  have t := joint_time k j 0
  rw [add_zero] at t
  rw [divide,samplesFin,grid,Int.cast_natCast,t,polygonFin_edge v k (ratio_mem _ (by simp))]

theorem divide_succ (v : Fin n → E) (k : Fin n) (j : Fin m) :
    divide v m (joint k j + 1) = blend (v k) (v (k+1)) (ratio j 1) := by
  by_cases h : j = finalIndex m
  · rw [h,joint_wrap,divide_joint,ratio_last,ratio_zero,blend_zero,blend_one]
  rw [joint_next _ h,divide_joint,ratio_next h]

omit [NeZero m] in
theorem blend_ratio (a b : E) (j : Fin m) (r : ℝ) :
    blend (blend a b (ratio j 0)) (blend a b (ratio j 1)) r = blend a b (ratio j r) := by
  unfold ratio blend
  simp only [div_eq_mul_inv]
  module

theorem divide_edge (v : Fin n → E) (k : Fin n) (j : Fin m) (r : ℝ) :
    blend (divide v m (joint k j)) (divide v m (joint k j + 1)) r =
      blend (v k) (v (k+1)) (ratio j r) := by
  rw [divide_joint,divide_succ,blend_ratio]

theorem divide_velocity (v : Fin n → E) (k : Fin n) (j : Fin m) :
    velocity (divide v m) (joint k j) = velocity v k := by
  have p : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  rw [velocity,edgeVector,divide_joint,divide_succ,velocity,edgeVector,Nat.cast_mul]
  have s : ratio j 1 = ratio j 0 + (m : ℝ)⁻¹ := by
    simp [ratio,add_div]
  rw [s]
  have e : blend (v k) (v (k+1)) (ratio j 0 + (m : ℝ)⁻¹) - blend (v k) (v (k+1)) (ratio j 0) =
      (m : ℝ)⁻¹ • (v (k+1) - v k) := by unfold blend; module
  rw [e,smul_smul,mul_assoc,mul_inv_cancel₀ p,mul_one]

theorem polygon_divide (v : Fin n → E) (m : ℕ) [NeZero m] :
    polygonFin (divide v m) = polygonFin v := by
  apply periodic_check (n:=n) (m:=m) (periodic_polygonFin _) (periodic_polygonFin _)
  intro k j r hr
  rw [polygonFin_edge _ _ (Ico_subset_Icc_self hr),joint_time,divide_edge,
    polygonFin_edge v k (ratio_mem _ (Ico_subset_Icc_self hr))]

end LeanK6.Divisibility.Refinement
end

