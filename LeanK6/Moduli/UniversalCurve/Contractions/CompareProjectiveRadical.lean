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

public import LeanK6.Moduli.UniversalCurve.Contractions.CompareProjectiveFields
public import Mathlib.RingTheory.Nakayama
public import Mathlib.Algebra.Module.Projective

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 175000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios.Contraction
open scoped Classical
universe u

open scoped TensorProduct
variable {R A B : Type u} [CommRing R] [AddCommGroup A] [AddCommGroup B]
    [Module R A] [Module R B]

theorem kernel_in_jacobson (f : A →ₗ[R] B)
    (h : ∀ (K : Type u) [Field K] [Algebra R K], Function.Injective (f.lTensor K))
    (v : A →ₗ[R] R) {x : A} (hx : f x = 0) : v x ∈ Ring.jacobson R := by
  rw [← Ideal.jacobson_bot,Ideal.jacobson]
  apply Submodule.mem_sInf.mpr
  rintro P ⟨_,hP⟩
  let : Field (R ⧸ P) := Ideal.Quotient.field P
  have e : (1 : R ⧸ P) ⊗ₜ[R] x = 0 := by
    apply h (R ⧸ P)
    rw [LinearMap.lTensor_tmul,hx,TensorProduct.tmul_zero,map_zero]
  have a := congrArg (v.lTensor (R ⧸ P)) e
  rw [LinearMap.lTensor_tmul,map_zero] at a
  have b := congrArg (TensorProduct.rid R (R ⧸ P)) a
  rw [TensorProduct.rid_tmul,map_zero,Algebra.smul_def,mul_one] at b
  exact Ideal.Quotient.eq_zero_iff_mem.mp b

theorem projective_fixed_zero [Module.Projective R A] (p : A →ₗ[R] A)
    (h : ∀ (v : A →ₗ[R] R) (y : A), v (p y) ∈ Ring.jacobson R) {x : A} (hx : p x = x) :
    x = 0 := by
  obtain ⟨s,hs⟩ := (Module.projective_def (R:=R) (P:=A)).mp inferInstance
  let I := Submodule.span R (s x '' ((s x).support : Set A))
  have hi : I.FG := Submodule.fg_span (Set.Finite.image _ (Finset.finite_toSet _))
  have mem (i : A) (a : i ∈ (s x).support) : s x i ∈ I :=
    Submodule.subset_span ⟨i,a,rfl⟩
  have expand : ∑ i ∈ (s x).support, s x i • i = x := hs x
  have eq (v : A →ₗ[R] R) : ∑ i ∈ (s x).support, s x i * v (p i) = v x := by
    have w := congrArg (fun y => v (p y)) expand
    simpa only [map_sum,map_smul,smul_eq_mul,hx] using w
  have small : I ≤ Ring.jacobson R • I := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,_,rfl⟩
    let v : A →ₗ[R] R := (FunLike.evalLinearMap R (A →₀ R) j).comp s
    change v x ∈ Ring.jacobson R • I
    rw [← eq v]
    refine Submodule.sum_mem _ fun i a => ?_
    rw [mul_comm]
    exact Submodule.smul_mem_smul (h v i) (mem i a)
  have z := Submodule.eq_bot_of_le_smul_of_le_jacobson (Ring.jacobson R) I hi small le_rfl
  have y : s x = 0 := by
    ext i
    by_cases a : i ∈ (s x).support
    · exact (Submodule.mem_bot R).mp (z ▸ mem i a)
    exact Finsupp.notMem_support_iff.mp a
  exact hs.injective (y.trans (map_zero s).symm)

end LeanK6.Divisibility.RootAlgebra.Ratios.Contraction
end
