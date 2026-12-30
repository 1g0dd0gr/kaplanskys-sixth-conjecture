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

public import LeanK6.TensorNorms.Filtrations.Dual

@[expose] public section

/-! # Companion recurrence with no reassociation of iterated words. -/
noncomputable section
namespace LeanK6.TraceBounds.Stage
open Matrix
open scoped Kronecker

variable {K X Y B P W S : Type} [Field K]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype B] [DecidableEq B]
  [Fintype P] [DecidableEq P] [Fintype W] [DecidableEq W] [Fintype S] [DecidableEq S]

def lift (X : Type) [DecidableEq X] {A D : Type} (F : Matrix A D K) :=
  (1 : Matrix X X K) ⊗ₖ F


section
variable (X : Type) [DecidableEq X]
  {A C D : Type} [Fintype C]

theorem lift_mul (F : Matrix A C K) (G : Matrix C D K) [Fintype X] :
    lift X (F*G) = lift X F * lift X G := by
  simp only [lift,← Matrix.mul_kronecker_mul,Matrix.one_mul]

theorem lift_add (F G : Matrix A D K) :
    lift X (F+G) = lift X F + lift X G := by
  simp only [lift,Matrix.kronecker_add]

theorem lift_smul (k : K) (F : Matrix A D K) :
    lift X (k • F) = k • lift X F := by
  ext i j
  simp only [lift,Matrix.kroneckerMap_apply,Matrix.smul_apply,smul_eq_mul,mul_left_comm]

end

variable (p : Matrix B W K) (L : Matrix B (X × B) K) (q : Matrix B P K)
  (a : Matrix P W K) (d : Matrix P (X × P) K) (w : Matrix Y P K)
  (E : Matrix B (X × Y) K)
  (π : Matrix W S K) (σ : Matrix (X × P) S K)
  (i : Matrix S W K) (j : Matrix S (X × P) K)
  (k : K)

def enlarge : Matrix B S K := p * π + k⁻¹ • (L * lift X q * σ)

def shift : Matrix S (X × S) K := j * lift X (a * π + d * σ)

omit [DecidableEq B] [DecidableEq P] [DecidableEq S] in
theorem enlarge_i (h : π * i = 1) (m : σ * i = 0) :
    enlarge p L q π σ k * i = p := by
  rw [enlarge,Matrix.add_mul,Matrix.smul_mul, Matrix.mul_assoc,Matrix.mul_assoc,h,m,
    Matrix.mul_one,Matrix.mul_zero,smul_zero,add_zero]

omit [DecidableEq B] [DecidableEq W] [DecidableEq S] in
theorem enlarge_j (h : π * j = 0) (m : σ * j = 1) :
    enlarge p L q π σ k * j = k⁻¹ • (L * lift X q) := by
  rw [enlarge,Matrix.add_mul,Matrix.smul_mul, Matrix.mul_assoc,Matrix.mul_assoc,h,m,
    Matrix.mul_one,Matrix.mul_zero,zero_add]

omit [DecidableEq Y] [DecidableEq B] [DecidableEq P] in
theorem residue (n : ℕ) (hk : k ≠ 0)
    (old : q * (k • d) + (k^n)⁻¹ • (E * lift X w) = L * lift X q) :
    q * d + (k^(n+1))⁻¹ • (E * lift X w) = k⁻¹ • (L * lift X q) := by
  rw [← old, smul_add, Matrix.mul_smul, inv_smul_smul₀ hk, smul_smul,pow_succ,_root_.mul_inv_rev]

omit [DecidableEq Y] [DecidableEq B] [DecidableEq W] [DecidableEq S] in
theorem advance (n : ℕ) (hk : k ≠ 0) (hq : q * a = p)
    (h : π * j = 0) (m : σ * j = 1)
    (old : q * (k • d) + (k^n)⁻¹ • (E * lift X w) = L * lift X q) :
    enlarge p L q π σ k * (k • shift a d π σ j) +
      (k^(n+1))⁻¹ • (L * lift X E * lift X (lift X w * σ)) =
      L * lift X (enlarge p L q π σ k) := by
  rw [shift,Matrix.mul_smul,← Matrix.mul_assoc,enlarge_j _ _ _ _ _ _ _ h m,
    Matrix.smul_mul,smul_inv_smul₀ hk,Matrix.mul_assoc,← lift_mul,Matrix.mul_add,
    ← Matrix.mul_assoc q, hq,← Matrix.mul_assoc q,
    Matrix.mul_assoc L (lift X E), ← lift_mul X E, ← Matrix.mul_assoc E,← Matrix.mul_smul,← lift_smul,← Matrix.mul_add,← lift_add,
    add_assoc,← Matrix.smul_mul,← Matrix.add_mul,residue _ _ _ _ _ _ _ hk old,Matrix.smul_mul]
  rfl

end LeanK6.TraceBounds.Stage
