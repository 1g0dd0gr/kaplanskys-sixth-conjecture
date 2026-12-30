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

public import LeanK6.SphereIntegrality.Arithmetic.DescentFamily
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Algebra.Polynomial.Splits

@[expose] public section

section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Closed-point equality of characteristic polynomials supplies both
trace identities, including the dual trace, without any assumption
of Frobenius semisimplicity. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000

namespace ClosedPointPolynomials
open Module Polynomial
variable {I : Type*} [Fintype I] [DecidableEq I]
  {A B U W : Matrix I I ℂ}

theorem reciprocal (h : A * B = 1) :
    B.charpolyRev = A.charpoly * C ((-1 : ℂ)^Fintype.card I * B.det) := by
  let f : ℂ →+* ℂ[X] := C
  have e : A.charmatrix * (-f.mapMatrix B) = 1 - (X : ℂ[X]) • B.map C := by
    rw [Matrix.charmatrix,mul_neg,sub_mul,← map_mul,h,map_one,neg_sub,
      Matrix.scalar_apply,← Matrix.smul_eq_diagonal_mul]
    rfl
  rw [Matrix.charpolyRev,← e,Matrix.det_mul,← map_neg,
    ← RingHom.map_det,Matrix.det_neg]
  rfl

theorem matrix_pair (h : A * B = 1) (j : U * W = 1) (e : A.charpoly = U.charpoly) :
    A.trace = U.trace ∧ B.trace = W.trace := by
  have d : A.det = U.det := by rw [Matrix.det_eq_sign_charpoly_coeff,e,← Matrix.det_eq_sign_charpoly_coeff]
  have b : A.det * B.det = 1 := by rw [← Matrix.det_mul,h,Matrix.det_one]
  have w : U.det * W.det = 1 := by rw [← Matrix.det_mul,j,Matrix.det_one]
  have f : B.det = W.det := by
    calc
      _ = B.det * (U.det * W.det) := by rw [w,mul_one]
      _ = W.det := by rw [← d,← mul_assoc,mul_comm B.det,b,one_mul]
  have z : B.charpolyRev = W.charpolyRev := by rw [reciprocal h,reciprocal j,e,f]
  constructor
  · rw [Matrix.trace_eq_neg_charpoly_nextCoeff,Matrix.trace_eq_neg_charpoly_nextCoeff U,e]
  exact neg_injective (by rw [← Matrix.coeff_charpolyRev_eq_neg_trace,
    ← Matrix.coeff_charpolyRev_eq_neg_trace W,z])

variable {Γ V : Type*} [Group Γ] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (ρ θ : Γ →* End ℂ V)

theorem pair (g : Γ) (h : (ρ g).charpoly = (θ g).charpoly) :
    LinearMap.trace ℂ V (ρ g) = LinearMap.trace ℂ V (θ g) ∧
      LinearMap.trace ℂ V (ρ g⁻¹) = LinearMap.trace ℂ V (θ g⁻¹) := by
  let b := finBasis ℂ V
  simp only [LinearMap.trace_eq_matrix_trace ℂ b]
  apply matrix_pair
  · rw [← LinearMap.toMatrix_mul,← map_mul,mul_inv_cancel,map_one,LinearMap.toMatrix_one]
  · rw [← LinearMap.toMatrix_mul,← map_mul,mul_inv_cancel,map_one,LinearMap.toMatrix_one]
  rwa [LinearMap.charpoly_toMatrix,LinearMap.charpoly_toMatrix]

end ClosedPointPolynomials
end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
end
end

section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
Identify the two pointwise trace expressions with the linear operators on Hom and
trace-zero endomorphisms.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
namespace ClosedPointPolynomials
open scoped TensorProduct
open Module
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

def action (A B : End ℂ V) : End ℂ (End ℂ V) where
  toFun T := A*T*B
  map_add' _ _ := by rw [mul_add,add_mul]
  map_smul' _ _ := by rw [mul_smul_comm,smul_mul_assoc]; rfl

theorem trace_action (A B : End ℂ V) :
    LinearMap.trace ℂ (End ℂ V) (action A B) =
    LinearMap.trace ℂ V A * LinearMap.trace ℂ V B := by
  let e := dualTensorHomEquiv ℂ V V
  let f := TensorProduct.map (Dual.transpose B) A
  have eq : (action A B).comp e.toLinearMap = e.toLinearMap.comp f := by
    ext l v w
    change A (dualTensorHom ℂ V V (l ⊗ₜ[ℂ] v) (B w)) =
      dualTensorHom ℂ V V (TensorProduct.map (Dual.transpose B) A (l ⊗ₜ[ℂ] v)) w
    rw [TensorProduct.map_tmul,dualTensorHom_apply,dualTensorHom_apply,map_smul]
    rfl
  have eq' : action A B = e.conj f := by
    apply LinearMap.ext
    intro T
    obtain ⟨t,rfl⟩ := e.surjective T
    rw [LinearEquiv.conj_apply]
    simpa only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
      using LinearMap.congr_fun eq t
  rw [eq',LinearMap.trace_conj']
  unfold f
  rw [LinearMap.trace_tensorProduct',LinearMap.trace_transpose',mul_comm]

variable [Nontrivial V] (A B : End ℂ V)
open scoped TensorProduct

def corrected : End ℂ (End ℂ V) :=
  action A B - (LinearMap.trace ℂ V).smulRight ((finrank ℂ V : ℂ)⁻¹ • (1 : End ℂ V))

theorem corrected_trace :
    LinearMap.trace ℂ (End ℂ V) (corrected A B) =
      LinearMap.trace ℂ V A * LinearMap.trace ℂ V B - 1 := by
  have hn : (finrank ℂ V : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (finrank_pos (R:=ℂ) (M:=V)).ne'
  rw [corrected,map_sub,trace_action,LinearMap.trace_smulRight,map_smul,
    LinearMap.trace_one,smul_eq_mul,inv_mul_cancel₀ hn]

theorem projected (h : B*A = 1) (T : End ℂ V) :
    corrected A B T ∈ LinearMap.ker (LinearMap.trace ℂ V) := by
  have hn : (finrank ℂ V : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (finrank_pos (R:=ℂ) (M:=V)).ne'
  change LinearMap.trace ℂ V (A*T*B - LinearMap.trace ℂ V T •
    ((finrank ℂ V : ℂ)⁻¹ • (1 : End ℂ V))) = 0
  rw [map_sub,map_smul,map_smul,LinearMap.trace_one,smul_eq_mul,smul_eq_mul,
    inv_mul_cancel₀ hn,mul_one,LinearMap.trace_mul_comm,← mul_assoc,h,one_mul,sub_self]

abbrev Traceless (V : Type*) [AddCommGroup V] [Module ℂ V] :=
  LinearMap.ker (LinearMap.trace ℂ V)

def restricted (h : B*A = 1) : End ℂ (Traceless V) :=
  ((corrected A B).codRestrict _ (projected A B h)).comp (Traceless V).subtype

theorem restricted_action (h : B*A = 1) (T : Traceless V) :
    (restricted A B h T).val = A * T.val * B := by
  change corrected A B T.val = _
  rw [corrected,LinearMap.sub_apply,LinearMap.smulRight_apply,
    LinearMap.mem_ker.mp T.property,zero_smul,sub_zero]; rfl

theorem restricted_trace (h : B*A = 1) :
    LinearMap.trace ℂ (Traceless V) (restricted A B h) =
      LinearMap.trace ℂ V A * LinearMap.trace ℂ V B - 1 := by
  rw [restricted,LinearMap.trace_comp_comm']
  exact corrected_trace A B

end ClosedPointPolynomials
end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
end
end

section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! One characteristic polynomial at a closed point controls the
trace and the dual trace over every extension of the residue field,
without diagonalizability. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000

namespace ClosedPointPolynomials
open Module Polynomial
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {A B : End ℂ V}

theorem det_poly (e : A.charpoly = B.charpoly) (f : ℂ[X]) :
    LinearMap.det (aeval A f) = LinearMap.det (aeval B f) := by
  have one (x : ℂ) : LinearMap.det (aeval A (X - C x)) =
      LinearMap.det (aeval B (X - C x)) := by
    have ex := congrArg (fun p : ℂ[X] => p.eval x) e
    rw [LinearMap.eval_charpoly,LinearMap.eval_charpoly] at ex
    rw [← neg_sub,← neg_one_mul, aeval_mul, aeval_mul, map_mul LinearMap.det, map_mul LinearMap.det]
    simp only [aeval_neg,aeval_one,map_sub,aeval_C,aeval_X,ex]
  have many (s : Multiset ℂ) :
      LinearMap.det (aeval A (s.map fun t => X - C t).prod) =
      LinearMap.det (aeval B (s.map fun t => X - C t).prod) := by
    induction s using Multiset.induction_on with
    | empty => simp
    | @cons z s ih =>
      rw [Multiset.map_cons,Multiset.prod_cons,map_mul,map_mul,map_mul,map_mul,one,ih]
  rw [(IsAlgClosed.splits f).eq_prod_roots]
  simp only [map_mul,aeval_C,many]

theorem charpoly_aeval (e : A.charpoly = B.charpoly) (f : ℂ[X]) :
    (aeval A f).charpoly = (aeval B f).charpoly := by
  apply Polynomial.funext
  intro x
  rw [LinearMap.eval_charpoly,LinearMap.eval_charpoly]
  simpa only [map_sub,aeval_C] using det_poly e (C x - f)

theorem charpoly_power (e : A.charpoly = B.charpoly) (n : ℕ) :
    (A^n).charpoly = (B^n).charpoly := by
  have h := charpoly_aeval e ((X : ℂ[X])^n)
  rw [aeval_X_pow,aeval_X_pow] at h
  exact h

theorem extension_pair {Γ : Type*} [Group Γ] (ρ θ : Γ →* End ℂ V)
    (g : Γ) (h : (ρ g).charpoly = (θ g).charpoly) (n : ℕ) :
    LinearMap.trace ℂ V (ρ (g^n)) = LinearMap.trace ℂ V (θ (g^n)) ∧
      LinearMap.trace ℂ V (ρ (g^n)⁻¹) = LinearMap.trace ℂ V (θ (g^n)⁻¹) :=
  pair ρ θ (g^n) (by rw [map_pow,map_pow]; exact charpoly_power h n)

end ClosedPointPolynomials
end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
end
end
