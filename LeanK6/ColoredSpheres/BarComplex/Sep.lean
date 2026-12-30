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

public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-!
# Regular trace and local separability (§3.3)

A free basis and nondegeneracy of the regular trace pairing on the closed
fiber give a bimodule section of multiplication. This is ordinary
separability for a possibly noncommutative algebra over a commutative
base that may have nilpotents.
-/
noncomputable section
open Module TensorProduct
namespace LeanK6.ColoredSpheres

variable {R A ι : Type*} [CommRing R] [Ring A] [Algebra R A]
  [Fintype ι] [DecidableEq ι]

/-- Ordinary regular trace for an associative algebra over R. -/
def reg (R : Type*) [CommRing R] (A : Type*) [Ring A] [Algebra R A] : A →ₗ[R] R :=
  (LinearMap.trace R A).comp (Algebra.lmul R A).toLinearMap

theorem reg_comm (R : Type*) [CommRing R] {A : Type*} [Ring A] [Algebra R A] (a b : A) :
    reg R A (a*b) = reg R A (b*a) := by
  change LinearMap.trace R A (Algebra.lmul R A (a*b)) =
    LinearMap.trace R A (Algebra.lmul R A (b*a))
  rw [map_mul (Algebra.lmul R A), map_mul (Algebra.lmul R A) b a, LinearMap.trace_mul_comm]

/-- The Gram matrix of the multiplication trace in a chosen basis. -/
def gram (e : Basis ι R A) : Matrix ι ι R :=
  fun i j => reg R A (e i * e j)

theorem unitDetOfFiber [IsLocalRing R] (G : Matrix ι ι R)
    (h : ((Ideal.Quotient.mk (IsLocalRing.maximalIdeal R)).mapMatrix G).det ≠ 0) :
    IsUnit G.det := by
  rw [← RingHom.map_det, Ne, Ideal.Quotient.eq_zero_iff_mem] at h
  exact IsLocalRing.notMem_maximalIdeal.mp h

/-- Matrix inverse constructs trace-dual elements, also for nonsplit rings. -/
theorem dual_exists (e : Basis ι R A) (h : IsUnit (gram e).det) :
    ∃ d : ι → A, ∀ i x, reg R A (d i * x) = e.repr x i := by
  let G := gram e
  let d := fun i => ∑ j, (G⁻¹ i j) • e j
  have dual (i j : ι) : reg R A (d i * e j) = e.repr (e j) i := by
    change reg R A ((∑ l, G⁻¹ i l • e l) * e j) = _
    rw [Finset.sum_mul, map_sum]
    simp only [Algebra.smul_mul_assoc, map_smul, smul_eq_mul]
    change (∑ l, G⁻¹ i l * G l j) = _
    rw [← Matrix.mul_apply, Matrix.nonsing_inv_mul G h, Matrix.one_apply,
      Basis.repr_self, Finsupp.single_apply]
  refine ⟨d,fun i => ?_⟩
  have heq : (reg R A).comp (LinearMap.mulLeft R (d i)) = e.coord i := by
    apply e.ext
    exact dual i
  intro x
  exact LinearMap.congr_fun heq x

variable (e : Basis ι R A) (d : ι → A)
  (hd : ∀ i x, reg R A (d i * x) = e.repr x i)

omit [Fintype ι] [DecidableEq ι] in
include hd in
theorem trace_detect {x y : A} (h : ∀ t, reg R A (t * x) = reg R A (t * y)) : x = y := by
  apply e.ext_elem
  intro i
  rw [← hd, ← hd, h]

omit [DecidableEq ι] in
include hd in
theorem dual_expansion (b : A) :
    (∑ i, reg R A (b * e i) • d i) = b := by
  apply trace_detect e d hd
  intro t
  rw [reg_comm R t, Finset.sum_mul, map_sum]
  simp only [Algebra.smul_mul_assoc, map_smul, hd, smul_eq_mul]
  conv_rhs =>
    rw [reg_comm R t, ← e.sum_repr t, Finset.mul_sum, map_sum]
  simp only [Algebra.mul_smul_comm, map_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

include hd in
theorem dual_product : (∑ i, e i * d i) = 1 := by
  apply trace_detect e d hd
  intro t
  rw [Finset.mul_sum, map_sum, mul_one]
  change _ = (LinearMap.trace R A) (Algebra.lmul R A t)
  rw [LinearMap.trace_eq_matrix_trace R e, Matrix.trace]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_assoc, reg_comm R, Matrix.diag_apply, LinearMap.toMatrix_apply]
  exact hd i (t * e i)

omit [DecidableEq ι] in
include hd in
theorem dual_central (a : A) :
    (∑ i, (a * e i) ⊗ₜ[R] d i) = ∑ j, e j ⊗ₜ[R] (d j * a) := by
  calc
    _ = ∑ i, ∑ j, e.repr (a * e i) j • e j ⊗ₜ[R] d i := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [TensorProduct.smul_tmul', ← TensorProduct.sum_tmul, e.sum_repr]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      conv_rhs =>
        rw [← dual_expansion e d hd (d j * a), TensorProduct.tmul_sum]
      simp only [mul_assoc, hd, TensorProduct.tmul_smul]

/-- A bimodule section of ordinary multiplication, written as a linear
map and its two equivariance laws for the outside factors. -/
structure SplitMul (R : Type*) [CommRing R] (A : Type*) [Ring A] [Algebra R A] where
  sec : A →ₗ[R] A ⊗[R] A
  splits : ∀ x, LinearMap.mul' R A (sec x) = x
  left : ∀ a x, sec (a*x) = TensorProduct.map (LinearMap.mulLeft R a) LinearMap.id (sec x)
  right : ∀ x a, sec (x*a) = TensorProduct.map LinearMap.id (LinearMap.mulRight R a) (sec x)

/-- No field assumption, no splitting of the base algebra, and no
separability hypothesis. -/
theorem splitOfDet (h : IsUnit (gram e).det) : Nonempty (SplitMul R A) := by
  obtain ⟨v,hv⟩ := dual_exists e h
  let s : A →ₗ[R] A ⊗[R] A :=
    { toFun := fun x => ∑ i, (x * e i) ⊗ₜ[R] v i
      map_add' := by intro x y; simp [add_mul, TensorProduct.add_tmul, Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        simp only [Algebra.smul_mul_assoc, RingHom.id_apply, Finset.smul_sum,
          TensorProduct.smul_tmul'] }
  have sl (x : A) : s x = ∑ i, (x * e i) ⊗ₜ[R] v i := rfl
  have sr (x : A) : s x = ∑ i, e i ⊗ₜ[R] (v i * x) :=
    dual_central e v hv x
  refine ⟨s, ?_, ?_, ?_⟩
  · intro x
    rw [sl, map_sum]
    simp only [LinearMap.mul'_apply, mul_assoc, ← Finset.mul_sum, dual_product e v hv, mul_one]
  · intro a x
    rw [sl, sl, map_sum]
    simp only [TensorProduct.map_tmul, LinearMap.mulLeft_apply, LinearMap.id_apply, mul_assoc]
  · intro x a
    rw [sr, sr, map_sum]
    simp only [TensorProduct.map_tmul, LinearMap.mulRight_apply, LinearMap.id_apply, mul_assoc]

/-- Ordinary separability lifts from invertibility of the trace matrix
on the closed fiber over a local ring, including a nonreduced one. -/
theorem splitOfFiber [IsLocalRing R]
    (h : ((Ideal.Quotient.mk (IsLocalRing.maximalIdeal R)).mapMatrix (gram e)).det ≠ 0) :
    Nonempty (SplitMul R A) := splitOfDet e (unitDetOfFiber _ h)

end LeanK6.ColoredSpheres

