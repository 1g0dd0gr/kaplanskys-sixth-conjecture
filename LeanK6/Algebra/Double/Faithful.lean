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

public import LeanK6.Algebra.Double.Cofree

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# The two regular legs detect every basis vector of H

An invariant functional on the second leg contracts it away. We use
the counit for the twisted right regular leg, and a unit functional
for the terminal object of a singleton tensor word.
-/
noncomputable section
namespace LeanK6.Power.Half.Double.Faithful
open Module LeanK6.GroundField

universe v
variable {K H : Type*} [Field K] [Ring H] [HopfAlgebra K H]
  {ι : Type v} [Fintype ι] [DecidableEq ι] (b : Basis ι K H)
  {t : Table ι} (hb : Fits b t)
  {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] {x : Slot ι → K}

theorem tensor_ne_zero (hx : Valid t x) (R : Action t K V) (S : Action t K W)
    (f : W → K) (hf : ∀ g l, ∑ j, S.mat g j l * f j = counit x g * f l)
    (l : W) (hl : f l ≠ 0) (h : ι) (hr : R.mat h ≠ 0) :
    (R.tensor hx S).mat h ≠ 0 := by
  intro e
  apply hr
  ext i k
  have z := congrArg (fun M : Matrix (V × W) (V × W) K => ∑ j, M (i,j) (k,l) * f j) e
  simp only [Action.tensor,combine_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.kronecker_apply,Finset.sum_mul,Matrix.zero_apply,zero_mul,Finset.sum_const_zero] at z
  have step (a c : ι) : (∑ j, comul x h a c * (R.mat a i k * S.mat c j l) * f j) =
      (comul x h a c * counit x c) * (R.mat a i k * f l) := by
    simp_rw [mul_assoc,← Finset.mul_sum,hf]
    ring
  rw [Finset.sum_comm] at z
  conv_lhs at z => enter [2,a]; rw [Finset.sum_comm]
  simp only [step,← Finset.sum_mul,hx.2.2.2.2.2.2.1,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
    ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true] at z
  exact (mul_eq_zero.mp z).resolve_right hl

theorem L_faithful (h : ι) : (L b hb).mat h ≠ 0 := by
  intro e
  have he : Algebra.lmul K H (b h) = 0 := by
    apply (LinearMap.toMatrix b b).injective
    rw [map_zero]
    exact e
  have z := congrArg (fun U : End K H => U 1) he
  change b h * 1 = 0 at z
  exact b.ne_zero h ((mul_one _).symm.trans z)

theorem D_counit (g l : ι) :
    ∑ j, (D b hb).mat g j l * counit (read b) j =
      counit (read b) g * counit (read b) l := by
  have he : ∑ j, b.coord j (b l * HopfAlgebra.antipode K (b g)) • b j =
      b l * HopfAlgebra.antipode K (b g) := b.sum_repr _
  have e := congrArg (Coalgebra.counit (R := K)) he
  simp only [map_sum,map_smul,smul_eq_mul,Bialgebra.counit_mul,HopfAlgebra.counit_antipode] at e
  rw [mul_comm]
  simp only [D,action,LinearMap.toMatrix_apply]
  exact e

theorem letter_ne_zero (i : ι) : (letter b hb).R.mat i ≠ 0 := by
  obtain ⟨l,hl⟩ : ∃ l, counit (read b) l ≠ 0 := by
    by_contra! h
    have q := (read_valid b hb).2.2.1
    simp only [h,mul_zero,Finset.sum_const_zero] at q
    exact zero_ne_one q
  exact tensor_ne_zero (read_valid b hb) _ (D b hb) (counit (read b))
    (D_counit b hb) l hl i (L_faithful b hb i)


end LeanK6.Power.Half.Double.Faithful
