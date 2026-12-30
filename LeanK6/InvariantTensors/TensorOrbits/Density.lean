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

public import LeanK6.InvariantTensors.TensorOrbits.Group
public import Mathlib.RingTheory.Localization.Away.AdjoinRoot

/-!
# Polynomial density on the generic fibre of the split group

The base ring can be embedded in a product of copies of the test field.
This applies both to the coefficients and to the image algebra of the
orbit map. Thus we can test identities successively in two group factors.
-/
@[expose] public section
noncomputable section
namespace LeanK6.IntegralTensors.Orbit.Split
open MvPolynomial

variable {I : Type*} (d : I → ℕ) [Fintype I] {E R : Type*} [Field E] [Infinite E] [CommRing R]

theorem polynomial_zero (P : Polys d E)
    (hp : ∀ g, IsGauge d g → eval (forward d g) P = 0) : P = 0 := by
  apply (mul_eq_zero.mp (show denominator d E * P = 0 from ?_)).resolve_left
    (denominator_ne_zero d E)
  apply MvPolynomial.funext
  intro v
  rw [map_mul,map_zero]
  let M : Matrices d E := fun i => Matrix.of fun u w => v ⟨i,u,w⟩
  by_cases hn : ∀ i, (M i).det ≠ 0
  · rw [show eval v P = 0 from hp (pack d M) (pack_ok d hn),mul_zero]
  push Not at hn
  obtain ⟨i,hi⟩ := hn
  have hv : (eval v).mapMatrix (matrix d E i) = M i := by
    ext u w
    change eval v (X ⟨i,u,w⟩) = _
    rw [eval_X]
    rfl
  rw [denominator,map_prod,
    Finset.prod_eq_zero (Finset.mem_univ i) (by rw [RingHom.map_det,hv,hi]),zero_mul]

theorem coord_zero {T : Type*} (φ : T → R →+* E)
    (hφ : ∀ x, (∀ t, φ t x = 0) → x = 0) (z : Coord d R)
    (hz : ∀ t g hg, point d (φ t) g hg z = 0) : z = 0 := by
  obtain ⟨n,P,hP⟩ := IsLocalization.Away.surj (denominator d R) z
  have he (t : T) : MvPolynomial.map (φ t) P = 0 := by
    apply polynomial_zero
    intro g hg
    rw [eval_map]
    change eval₂Hom (φ t) (forward d g) P = 0
    rw [← point_poly d (φ t) g hg,← hP,map_mul,hz t g hg,zero_mul]
  have h0 : P = 0 := by
    ext k
    change P.coeff k = 0
    apply hφ
    intro t
    rw [← coeff_map,he]
    rfl
  apply (IsLocalization.Away.algebraMap_pow_isUnit (S := Coord d R) (denominator d R) n).mul_left_inj.mp
  rw [zero_mul,hP,h0,map_zero]

theorem coord_ext {T : Type*} (φ : T → R →+* E)
    (hφ : ∀ x, (∀ t, φ t x = 0) → x = 0) (x y : Coord d R)
    (h : ∀ t g hg, point d (φ t) g hg x = point d (φ t) g hg y) : x = y := by
  apply sub_eq_zero.mp
  apply coord_zero d φ hφ
  intro t g hg
  rw [map_sub,h,sub_self]

theorem coord_finite (R : Type*) [CommRing R] : Algebra.FiniteType R (Coord d R) :=
  inferInstance

theorem inc_eq (R : Type*) [CommRing R] : inc d R = algebraMap R (Coord d R) := rfl

end LeanK6.IntegralTensors.Orbit.Split
