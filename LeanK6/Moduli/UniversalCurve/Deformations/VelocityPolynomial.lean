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

public import LeanK6.Moduli.UniversalCurve.LineBundles.LineCoverReflect
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 175000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios.Models.Velocity.Polynomials
open Polynomial
open scoped Classical

variable {K : Type} [Field K] [Infinite K] (p q : K[X])

theorem constant (h : ∀ x y : K, x * y = 1 → p.eval x = q.eval y) (x y : K) :
    p.eval x = p.eval y := by
  by_cases z : p = 0
  · simp [z]
  have k : p * X ^ q.natDegree = q.reverse := by
    apply mul_right_cancel₀ (X_ne_zero (R:=K))
    apply Polynomial.funext
    intro t
    rw [eval_mul,eval_mul,eval_pow,eval_X,eval_mul,eval_X]
    by_cases a : t = 0
    · rw [a,mul_zero,mul_zero]
    have r : q.reverse.eval t = q.eval t⁻¹ * t ^ q.natDegree := by
      simpa only [reverse,coe_aeval_eq_eval] using
        (Contraction.LineCover.reflect_eval (mul_inv_cancel₀ a) q le_rfl)
    rw [r,h t t⁻¹ (mul_inv_cancel₀ a)]
  have r := q.reverse_natDegree_le
  rw [← k,natDegree_mul z (pow_ne_zero _ X_ne_zero),natDegree_X_pow] at r
  rw [eq_C_of_natDegree_eq_zero (show p.natDegree = 0 by omega),eval_C,eval_C]

theorem overlap (h : ∀ x y : K, x * y = 1 → p.eval x = q.eval y) (x y : K) :
    p.eval x = q.eval y :=
  (constant p q h x 1).trans ((h 1 1 (one_mul _)).trans
    (constant q p (fun a b e => (h b a ((mul_comm b a).trans e)).symm) 1 y))

theorem zero (h : ∀ x y : K, x * y = 1 → p.eval x + x ^ 2 * q.eval y = 0)
    (h0 : p.eval 0 = 0) (h1 : p.eval 1 = 0) (hi : q.eval 0 = 0) :
    (∀ x, p.eval x = 0) ∧ (∀ y, q.eval y = 0) := by
  obtain ⟨a,rfl⟩ := X_dvd_iff.mpr (p.coeff_zero_eq_eval_zero.trans h0)
  obtain ⟨b,rfl⟩ := X_dvd_iff.mpr (q.coeff_zero_eq_eval_zero.trans hi)
  have hb (x y : K) (e : x*y = 1) : a.eval x = (-b).eval y := by
    have k := h x y e
    rw [eval_mul,eval_X,eval_mul,eval_X,pow_two,mul_assoc x x,← mul_assoc x y,e,one_mul,
      ← mul_add] at k
    rw [eval_neg]
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp k).resolve_left (left_ne_zero_of_mul_eq_one e))
  rw [eval_mul,eval_X,one_mul] at h1
  constructor
  · intro x
    rw [eval_mul,constant a (-b) hb x 1,h1,mul_zero]
  intro y
  have k := overlap a (-b) hb 1 y
  rw [h1,eval_neg] at k
  rw [eval_mul,neg_eq_zero.mp k.symm,mul_zero]

end LeanK6.Divisibility.RootAlgebra.Ratios.Models.Velocity.Polynomials
end
