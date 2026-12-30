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

public import LeanK6.Moduli.UniversalCurve.CoverCohomology.Cover
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 4600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6600

namespace LeanK6.Divisibility.RootAlgebra.Ratios.Contraction
open scoped Classical

variable {R U V W : Type} [CommRing R] [CommRing U] [CommRing V] [CommRing W]
  [Algebra R U] [Algebra R V] [Algebra R W]

open Polynomial

variable [Algebra R[X] U] [IsScalarTower R R[X] U]
  {Q : Type} [AddCommGroup Q] [Module R Q]
  (l : U →ₐ[R] W) (y : W) (d : W →ₗ[R] Q) (J : Submodule R Q)

def shifts (u : U) : Prop := ∀ b : ℕ, d (l u * y ^ b) ∈ J

omit [Algebra R[X] U] [IsScalarTower R R[X] U] in
theorem shifts_add {u v : U} (hu : shifts l y d J u) (hv : shifts l y d J v) :
    shifts l y d J (u + v) := by
  intro b
  rw [map_add, add_mul, map_add]
  exact J.add_mem (hu b) (hv b)

omit [IsScalarTower R R[X] U] in
theorem shifts_X (hinv : l (algebraMap R[X] U X) * y = 1)
    (hl : ∀ u, d (l u) = 0) {u : U} (hu : shifts l y d J u) :
    shifts l y d J ((X : R[X]) • u) := by
  intro b
  cases b with
  | zero => simp [hl]
  | succ b =>
    rw [Algebra.smul_def, map_mul l, pow_succ', mul_mul_mul_comm, hinv, one_mul]
    exact hu b

theorem shifts_polynomial (hinv : l (algebraMap R[X] U X) * y = 1)
    (hl : ∀ u, d (l u) = 0) {u : U} (hu : shifts l y d J u) (p : R[X]) :
    shifts l y d J (p • u) := by
  induction p using Polynomial.induction_on with
  | C a =>
    intro b
    rw [Algebra.smul_def, ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply,
      ← Algebra.smul_def, map_smul, smul_mul_assoc, map_smul]
    exact J.smul_mem a (hu b)
  | add p q hp hq =>
    rw [add_smul]
    exact shifts_add l y d J hp hq
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc, mul_comm _ X, mul_smul]
    exact shifts_X l y d J hinv hl h

end LeanK6.Divisibility.RootAlgebra.Ratios.Contraction
end
