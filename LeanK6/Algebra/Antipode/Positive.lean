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

public import LeanK6.Algebra.Antipode.Radford
public import LeanK6.Algebra.GroundField
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basis
public import Mathlib.FieldTheory.IsAlgClosed.Basic

public section

/-! # Positivity for projectively finite-order inner automorphisms -/
noncomputable section
namespace LeanK6.TraceBounds.AntipodeTrace
open Module Matrix ComplexConjugate
open scoped Matrix
set_option maxHeartbeats 500000

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem sum_zero {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (hz : ∑ i ∈ s, f i = 0) (hf : ∀ i ∈ s, 0 ≤ f i) : ∀ i ∈ s, f i = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg hf).mp hz

omit [DecidableEq n] in
private theorem gram (A : Matrix n n ℂ) :
    (Aᴴ * A).trace.re = ∑ i, ∑ j, Complex.normSq (A j i) := by
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply,conjTranspose_apply,Complex.star_def,
    mul_comm (conj _),Complex.mul_conj,Complex.re_sum,Complex.ofReal_re]

/-- A finite order matrix is conjugate to the conjugate transpose of its inverse.
Only the resulting trace identity is needed. -/
theorem trace_of_period (A B : Matrix n n ℂ) {m : ℕ} (hm : 0 < m) (h : A^m = 1)
    (hab : A * B = 1) : B.trace = conj A.trace := by
  let U := fun i : ℕ => (A^i)ᴴ * A^i
  let T := ∑ i ∈ Finset.range m, U i
  have hin : Function.Injective (LinearMap.mulLeft ℂ T) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro W hw
    change T * W = 0 at hw
    have base : (Wᴴ * (T * W)).trace.re = 0 := by simp [hw]
    have term (i : ℕ) : Wᴴ * (U i * W) = (A^i * W)ᴴ * (A^i * W) := by
      simp only [U,conjTranspose_mul,mul_assoc]
    simp only [T,Finset.sum_mul,Finset.mul_sum,term,trace_sum,Complex.re_sum,gram] at base
    have h₀ := sum_zero base (fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _) 0 (Finset.mem_range.mpr hm)
    simp only [pow_zero,one_mul] at h₀
    ext i j
    have hj := sum_zero h₀ (fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
      j (Finset.mem_univ j)
    exact Complex.normSq_eq_zero.mp (sum_zero hj (fun _ _ => Complex.normSq_nonneg _)
      i (Finset.mem_univ i))
  obtain ⟨W,hw⟩ := LinearMap.injective_iff_surjective.mp hin 1
  change T * W = 1 at hw
  have hw' : W * T = 1 := hin (by simp only [LinearMap.mulLeft_apply,← mul_assoc,hw,one_mul,mul_one])
  have he : Aᴴ * T * A = T := by
    have term (i : ℕ) : Aᴴ * U i * A = U (i+1) := by
      simp only [U,pow_succ,conjTranspose_mul,mul_assoc]
    simp only [T,Finset.mul_sum,Finset.sum_mul,term]
    have hs := (Finset.sum_range_succ' U m).symm.trans (Finset.sum_range_succ U m)
    rw [show U m = U 0 from by simp only [U,h,pow_zero]] at hs
    exact add_right_cancel hs
  have hva : T * B = Aᴴ * T := by rw [← he, mul_assoc _ A B, hab, mul_one, he]
  have hs : W * (T * B) = W * (Aᴴ * T) := congrArg (W * ·) hva
  rw [← mul_assoc,hw',one_mul] at hs
  rw [hs,← mul_assoc,trace_mul_cycle,hw,one_mul,trace_conjTranspose,Complex.star_def]

variable {K : Type*} [Field K] [IsAlgClosed K]

theorem positive_trace [Nonempty n] (φ : K →+* ℂ) (A B : Matrix n n K)
    {m : ℕ} (hm : 0 < m) (ha : ∀ X, X * A^m = A^m * X) (hab : A * B = 1)
    (hba : B * A = 1) :
    0 ≤ (φ (A.trace * B.trace)).re ∧
    ((φ (A.trace * B.trace)).re = 0 → A.trace = 0) := by
  have hc : A^m ∈ Set.center (Matrix n n K) := Semigroup.mem_center_iff.mpr ha
  rw [Matrix.center_eq_range] at hc
  obtain ⟨c,hc⟩ := hc
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq c hm
  have comm : Commute A B := hab.trans hba.symm
  have hn : a ≠ 0 := by
    intro h
    have h₀ : A^m = 0 := by rw [← hc,← ha,h,zero_pow hm.ne',map_zero]
    have hone := comm.mul_pow m
    rw [h₀,zero_mul,hab,one_pow] at hone
    exact one_ne_zero hone
  let X := a⁻¹ • A
  let Y := a • B
  have he : X^m = 1 := by
    dsimp [X]
    rw [smul_pow,inv_pow,ha,← hc,scalar_apply,← smul_one_eq_diagonal,inv_smul_smul₀]
    exact (ha ▸ pow_ne_zero m hn)
  have hXY : X * Y = 1 := by
    simp only [X,Y,smul_mul_assoc,mul_smul_comm,hab,smul_inv_smul₀ hn]
  have ht (D : Matrix n n K) : (φ.mapMatrix D).trace = φ D.trace := by
    simp only [Matrix.trace,diag_apply,RingHom.mapMatrix_apply,Matrix.map_apply,map_sum]
  have hu := trace_of_period (φ.mapMatrix X) (φ.mapMatrix Y) hm
    (by rw [← map_pow,he,map_one]) (by rw [← map_mul,hXY,map_one])
  rw [ht,ht] at hu
  have hc' : A.trace * B.trace = X.trace * Y.trace := by
    simp only [X,Y,trace_smul,smul_eq_mul]
    rw [mul_mul_mul_comm,inv_mul_cancel₀ hn,one_mul]
  rw [hc',map_mul,hu,Complex.mul_conj,Complex.ofReal_re]
  refine ⟨Complex.normSq_nonneg _,fun hz => ?_⟩
  have hx : X.trace = 0 := φ.injective ((Complex.normSq_eq_zero.mp hz).trans (map_zero φ).symm)
  rwa [show X = a⁻¹ • A from rfl,trace_smul,smul_eq_mul,mul_eq_zero,
    or_iff_right (inv_ne_zero hn)] at hx

end LeanK6.TraceBounds.AntipodeTrace

end

/-! # Nonvanishing of the square trace via the split algebra and a normalized integral -/
noncomputable section
namespace LeanK6.TraceBounds.AntipodeTrace
open Module Coalgebra HopfAlgebra TensorProduct LeanK6.RegularTrace Coregular
set_option maxHeartbeats 500000

variable {K H : Type*} [Field K] [Ring H] [HopfAlgebra K H]
local notation "S" => antipode K (A := H)
local notation "ε" => counit (R := K) (A := H)
local notation "Λ" => dualTrace K (H := H)
local notation "σ" => square K (H := H)

open LeanK6.GroundField

variable {n : ℕ} {d : Fin n → ℕ} (e : H ≃ₐ[K] SplitAlg K d)

private theorem entry (a : BlockIx d) (x : H) :
    (splitBasis e).repr x a = e x a.1 a.2.1 a.2.2 := by
  exact splitBasis_repr e x a

private theorem coeff (a : BlockIx d) (i : Fin n) (u v : Fin (d i)) :
    e (splitBasis e a) i u v = if a = ⟨i,u,v⟩ then 1 else 0 := by
  exact (entry e ⟨i,u,v⟩ _).symm.trans ((splitBasis e).repr_self_apply _ _)

include e in
theorem sandwich (A B : H) (f : Module.End K H) (h : ∀ x, f x = A * x * B) :
    LinearMap.trace K H f = ∑ i, (e A i).trace * (e B i).trace := by
  rw [LinearMap.trace_eq_matrix_trace K (splitBasis e)]
  simp only [Matrix.trace,Matrix.diag_apply,LinearMap.toMatrix_apply,entry,h,
    map_mul,Pi.mul_apply,Fintype.sum_sigma,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Matrix.mul_apply,Finset.sum_eq_single v]
  · simp [Matrix.mul_apply,coeff,mul_ite]
  · intro z _ h
    simp [Matrix.mul_apply,coeff,Ne.symm h]
  · simp

namespace Integral
variable (E : Integral K H) [Module.Finite K H] [CharZero K] [IsAlgClosed K]
    [IsSemisimpleRing H] [∀ i, NeZero (d i)]

include E e in
theorem trace_ne_zero (φ : K →+* ℂ) : LinearMap.trace K H σ ≠ 0 := by
  obtain ⟨A,B,m,hab,hba,he,hm,hc⟩ := E.inner_periodic
  have com (i : Fin n) (X : Matrix (Fin (d i)) (Fin (d i)) K) :
      X * (e A i)^m = (e A i)^m * X := by
    have h := congrArg (fun z => e z i) (hc (e.symm (Pi.single i X)))
    simpa only [map_mul,map_pow,AlgEquiv.apply_symm_apply,Pi.mul_apply,Pi.pow_apply,
      Pi.single_eq_same] using h
  have hh (i : Fin n) := positive_trace φ (e A i) (e B i) hm (com i)
    (by rw [← Pi.mul_apply,← map_mul,hab,map_one,Pi.one_apply])
    (by rw [← Pi.mul_apply,← map_mul,hba,map_one,Pi.one_apply])
  intro hz
  rw [sandwich e A B _ he] at hz
  have hr : (φ (∑ i, (e A i).trace * (e B i).trace)).re = 0 := by simp [hz]
  rw [map_sum,Complex.re_sum] at hr
  have hat (i : Fin n) : (e A i).trace = 0 :=
    (hh i).2 ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => (hh j).1).mp hr i (Finset.mem_univ i))
  have h := E.trace_e
  have et (x : H) : (Algebra.lmul K H E.e * σ) x = A * x * (B * E.e) := by
    change E.e * σ x = _
    rw [← mul_assoc,← he,E.right,E.left]
  rw [dualTrace_apply,sandwich e A (B * E.e) _ et] at h
  simp [hat] at h

include E e in
theorem involutive_square (φ : K →+* ℂ) : σ * σ = 1 := by
  have hn : Λ 1 ≠ 0 := by
    rw [dualTrace_apply,map_one,one_mul]
    exact E.trace_ne_zero e φ
  have hg : E.distinguished = 1 := by
    have h : Λ 1 • E.distinguished = Λ 1 • (1:H) :=
      (E.side_dualTrace 1).symm.trans (side_unit _)
    exact smul_right_injective _ hn h
  ext x
  simpa only [hg,one_mul,mul_one,mul_apply_eq_comp,one_apply_eq_self] using E.fourth x

end Integral
end LeanK6.TraceBounds.AntipodeTrace
