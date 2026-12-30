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

public import LeanK6.Algebra.Antipode.Bending

public section

/-!
# A sufficient coordinate construction for scalar responses

No Hopf algebra is assumed here.  The coefficients are A(h,r) = ρ(h₂), C(h,r) = ρ(S h₁) in an
expansion of the coproduct. W(h) is right multiplication in the dual
algebra by the h-th dual basis element.
-/

namespace LeanK6.TracePairing
open Matrix
open scoped Kronecker

variable {K : Type*} [Field K] {B V : Type*} [Fintype V] [DecidableEq V]

/-- A bilinear family is determined by its values on pairs of matrix units. -/
@[expose] def assemble (W : Matrix V V K →ₗ[K] Matrix V V K →ₗ[K] Matrix B B K)
    (u x : V × V) : Matrix B B K :=
  W (single u.1 x.1 1) (single u.2 x.2 1)

theorem insertion_assemble
    (W : Matrix V V K →ₗ[K] Matrix V V K →ₗ[K] Matrix B B K)
    (f g : Matrix V V K) :
    insertion (assemble W) f g = W f g := by
  have expand (x : Matrix V V K) :
      x = ∑ i, ∑ j, x i j • single i j (1 : K) := by
    simpa only [Matrix.smul_single, smul_eq_mul, mul_one] using matrix_eq_sum_single x
  conv_rhs =>
    rw [expand f, expand g]
  simp only [LinearMap.map_sum₂, LinearMap.map_smul₂]
  simp only [map_sum, map_smul,
    Finset.smul_sum, insertion, Fintype.sum_prod_type,
    Matrix.kronecker_apply, mul_smul, assemble]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]

variable {H R : Type*} [Fintype H] [Fintype R]

/-- A matrix coefficient, followed by multiplication on the B factor. -/
@[expose] def actionProbe (A C : H → R → Matrix V V K) (W : H → Matrix B B K) :
    Matrix V V K →ₗ[K] Matrix V V K →ₗ[K] Matrix B B K :=
  LinearMap.mk₂ K
    (fun f g => ∑ h, trace (f * (∑ r, A h r * g * C h r)) • W h)
    (by intros; simp only [Matrix.add_mul, trace_add, add_smul, Finset.sum_add_distrib])
    (by intros; simp only [Matrix.smul_mul, trace_smul, smul_eq_mul,
      mul_smul, Finset.smul_sum])
    (by intros; simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib,
      trace_add, add_smul])
    (by intros; simp only [Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul,
      mul_smul, ← Finset.smul_sum])

end LeanK6.TracePairing
