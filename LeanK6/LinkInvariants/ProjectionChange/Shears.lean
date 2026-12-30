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

public import LeanK6.LinkInvariants.Limits.Reparametrize
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.StereoChange
open LinkLimit LinkApprox Framing LeanK6.Statements.Links
open Set Filter Topology Function
open scoped Classical
variable {I J C E : Type*} {l : Filter I} {k : Filter J} {a b c d x t u r s : ℝ}
    {n m : ℕ} [NeZero n] [NeZero m] {D : Type}


open Matrix

variable [Fintype E] [DecidableEq E] {M N : Matrix E E ℝ} {i j : E}

def Deforms (M : Matrix E E ℝ) : Prop :=
  ∃ H : unitInterval → Matrix E E ℝ, Continuous H ∧ H 0 = 1 ∧ H 1 = M ∧ ∀ t, 0 < (H t).det

theorem Deforms.mul (p : Deforms M) (q : Deforms N) : Deforms (M*N) := by
  obtain ⟨F,c,i,e,h⟩ := p
  obtain ⟨G,d,j,f,g⟩ := q
  refine ⟨fun t => F t * G t,?_,by simp [i,j],by simp only [e,f],fun t => ?_⟩
  · exact c.mul d
  rw [Matrix.det_mul]
  exact mul_pos (h _) (g _)

theorem shear (p : i ≠ j) (a : ℝ) : Deforms (transvection i j a) := by
  refine ⟨fun t => transvection i j (t.val*a),?_,by simp,by simp,fun t => ?_⟩
  · apply continuous_matrix
    intro k l
    simp only [transvection,Matrix.add_apply,single_apply]
    split <;> fun_prop
  rw [det_transvection_of_ne _ _ p]
  exact one_pos

theorem diagonal_two (p : i ≠ j) (h : a ≠ 0) :
    diagonal (fun k => if k = i then a else if k = j then a⁻¹ else 1) =
    transvection i j (a-1) * transvection j i 1 *
      transvection i j (a⁻¹-1) * transvection j i (-a) := by
  ext k l
  by_cases u : k = i <;> by_cases v : k = j <;> by_cases w : l = i <;> by_cases z : l = j
  all_goals subst_vars
  all_goals try contradiction
  all_goals
    simp [*,diagonal_apply,p.symm]
    simp [*,transvection,single_apply,Matrix.one_apply,p.symm]
  all_goals try split_ifs
  all_goals grind

theorem special (M : SpecialLinearGroup E ℝ) [Nontrivial E] : Deforms M.val := by
  apply SpecialLinearGroup.diagonal_transvection_induction'
    (fun M : SpecialLinearGroup E ℝ => Deforms M.val)
  · intro i j h a ha
    rw [SpecialLinearGroup.diag2n_coe,diagonal_two h ha]
    exact (((shear h _).mul (shear h.symm _)).mul (shear h _)).mul (shear h.symm _)
  · exact fun _ _ h a => shear h a
  exact fun _ _ p q => p.mul q


def entryScale (i : E) (a : ℝ) := diagonal fun j => if j=i then a else 1

omit [Fintype E] in
@[simp] theorem entryScale_one (i : E) : entryScale i 1 = 1 := by simp [entryScale]

@[simp] theorem det_scale (i : E) (a : ℝ) : (entryScale i a).det = a := by
  simp [entryScale,Matrix.det_diagonal]

theorem mul_scale (i : E) (h : a ≠ 0) : entryScale i a⁻¹ * entryScale i a = 1 := by
  rw [entryScale,entryScale,diagonal_mul_diagonal,← diagonal_one]
  congr 1
  funext j
  split <;> simp [h]

theorem scale (i : E) (h : 0 < a) : Deforms (entryScale i a) := by
  refine ⟨fun t => entryScale i (1-t.val+t.val*a),?_,by simp,by simp,fun t => ?_⟩
  · apply Continuous.matrix_diagonal
    apply continuous_pi
    intro j
    split <;> fun_prop
  rw [det_scale]
  rcases t.property.1.eq_or_lt with u|u
  · simp [← u]
  exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr t.property.2) (mul_pos u h)

theorem positive_path [Nontrivial E] (p : 0 < M.det) : Deforms M := by
  obtain ⟨i⟩ := (inferInstance : Nonempty E)
  have h : (M * entryScale i M.det⁻¹).det = 1 := by
    rw [Matrix.det_mul,det_scale,mul_inv_cancel₀ p.ne']
  have w := (special ⟨_,h⟩).mul (scale i p)
  change Deforms (M * entryScale i M.det⁻¹ * entryScale i M.det) at w
  rwa [mul_assoc,mul_scale i p.ne',mul_one] at w

end LeanK6.Divisibility.StereoChange
end

