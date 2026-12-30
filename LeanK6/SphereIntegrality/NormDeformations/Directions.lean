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
public import LeanK6.SphereIntegrality.NormDeformations.Circle

@[expose] public section
noncomputable section
namespace SphereIntegrality
open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 6200
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Tilt
open scoped RealInnerProductSpace
open Finset

def axis (j : ℕ) : ℂ := ⟨1,j⟩

theorem inner_components (x y : ℂ) : ⟪x,y⟫ = x.re*y.re + x.im*y.im := by
  change (y * (starRingEnd ℂ) x).re = _
  simp [Complex.mul_re]; ring

theorem inner_axis (j : ℕ) (x : ℂ) : ⟪axis j,x⟫ = x.re + (j:ℝ)*x.im := by
  rw [inner_components,axis]; simp

theorem norm_axis (j : ℕ) : ‖axis j‖ ≤ 1 + (j:ℝ) := by
  simpa [axis] using Complex.norm_le_abs_re_add_abs_im (axis j)

def lengthFactor (n : ℕ) : ℝ := 2 * (n:ℝ)^2 + 3

theorem factor_pos (n : ℕ) : 0 < lengthFactor n := by unfold lengthFactor; positivity

theorem axis_pair {n j k : ℕ} (h : j < k) (hj : j ≤ n*n) (x : ℂ) :
    ‖x‖ ≤ lengthFactor n * max |⟪axis j,x⟫| |⟪axis k,x⟫| := by
  rw [inner_axis,inner_axis]
  let m := max |x.re + (j:ℝ)*x.im| |x.re + (k:ℝ)*x.im|
  have a : |x.re + (j:ℝ)*x.im| ≤ m := le_max_left _ _
  have b : |x.re + (k:ℝ)*x.im| ≤ m := le_max_right _ _
  have c : 1 ≤ (k:ℝ)-j := by
    rw [le_sub_iff_add_le,add_comm]
    exact_mod_cast h
  have e : |x.im| ≤ 2*m := by
    have l : |((k:ℝ)-j)*x.im| ≤ 2*m := abs_le.mpr ⟨by linarith [abs_le.mp a,abs_le.mp b],
      by linarith [abs_le.mp a,abs_le.mp b]⟩
    rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ (k:ℝ)-j)] at l
    nlinarith [abs_nonneg x.im]
  have r : |x.re| ≤ m + (j:ℝ)*|x.im| := by
    simpa [abs_mul] using (abs_sub (x.re + (j:ℝ)*x.im) ((j:ℝ)*x.im)).trans
      (add_le_add_left a _)
  have l : (j:ℝ) ≤ (n:ℝ)^2 := by rw [sq]; exact_mod_cast hj
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  change _ ≤ lengthFactor n * m
  unfold lengthFactor
  nlinarith only [r,e,mul_le_mul_of_nonneg_right l (abs_nonneg x.im),
    mul_le_mul_of_nonneg_left e (sq_nonneg (n:ℝ))]

theorem axis_exists {ι : Type} [Fintype ι] {n : ℕ} (h : Fintype.card ι ≤ n) (w : ι → ℂ) :
    ∃ e : ℂ, ‖e‖ ≤ 1+(n:ℝ)^2 ∧ ∀ i j, ‖w i - w j‖ ≤ lengthFactor n * |⟪e,w i-w j⟫| := by
  by_contra! bad
  have ex (j : Fin (n*n+1)) : ∃ p : ι × ι,
      lengthFactor n * |⟪axis j.val,w p.1-w p.2⟫| < ‖w p.1-w p.2‖ := by
    have b : (j.val:ℝ) ≤ (n:ℝ)^2 := by rw [sq]; exact_mod_cast Nat.le_of_lt_succ j.isLt
    obtain ⟨u,v,t⟩ := bad _ ((norm_axis j.val).trans (by linarith))
    exact ⟨(u,v),t⟩
  choose p f using ex
  have m : Fintype.card (ι × ι) < Fintype.card (Fin (n*n+1)) := by
    rw [Fintype.card_prod,Fintype.card_fin]
    exact Nat.lt_succ_of_le (Nat.mul_le_mul h h)
  have lt {j k : Fin (n*n+1)} (e : p j = p k) (l : j.val < k.val) : False := by
    have b := f j
    rw [e] at b
    have r := axis_pair l (Nat.le_of_lt_succ j.isLt) (w (p k).1 - w (p k).2)
    rw [mul_max_of_nonneg _ _ (factor_pos n).le] at r
    exact (max_lt b (f k)).not_ge r
  obtain ⟨j,k,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt p m
  rcases lt_or_gt_of_ne ne with l|l
  · exact lt e l
  · exact lt e.symm l


def wideRadius (n : ℕ) (R : ℝ) : ℝ := (lengthFactor n * R + 1)*(1+(n:ℝ)^2)+1

theorem wide_large (n : ℕ) {R : ℝ} (h : 0 ≤ R) : R < wideRadius n R := by
  unfold wideRadius lengthFactor
  nlinarith [sq_nonneg (n:ℝ), mul_nonneg h (sq_nonneg (n:ℝ)),
    mul_nonneg h (sq_nonneg ((n:ℝ)^2))]

theorem long_direction {ι : Type} [Fintype ι] {n : ℕ} {R : ℝ} (r : 0 ≤ R)
    (h : Fintype.card ι ≤ n) {w : ι → ℂ} (inj : Function.Injective w) :
    ∃ p : ℂ, ‖p‖ < wideRadius n R ∧ Function.Injective (fun i => ⟪p,w i⟫) ∧
      ∀ i j, i ≠ j → R*‖w j - w i‖ < |⟪p,w j - w i⟫| := by
  obtain ⟨e,b,g⟩ := axis_exists h w
  let a := lengthFactor n * R + 1
  have f := factor_pos n
  have a₀ : 0 < a := by unfold a; positivity
  let p := a • e
  have sep (i j : ι) (ne : i ≠ j) : R*‖w j - w i‖ < |⟪p,w j - w i⟫| := by
    have u := g j i
    have d : 0 < ‖w j - w i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (inj.ne ne.symm))
    have q : 0 < |⟪e,w j-w i⟫| := pos_of_mul_pos_right (d.trans_le u) f.le
    rw [show p = a • e from rfl,real_inner_smul_left, abs_mul,abs_of_pos a₀]
    unfold a
    linarith [mul_le_mul_of_nonneg_left u r]
  refine ⟨p,?_,?_,sep⟩
  · rw [show p = a • e from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos a₀]
    exact (mul_le_mul_of_nonneg_left b a₀.le).trans_lt (lt_add_one _)
  intro i j e
  by_contra ne
  change ⟪p,w i⟫ = ⟪p,w j⟫ at e
  have d := sep _ _ ne
  rw [inner_sub_right,e,sub_self,abs_zero] at d
  exact (mul_nonneg r (norm_nonneg _)).not_gt d

end Tilt
end SphereIntegrality
end
