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

public import LeanK6.TensorNorms.Filtrations.Read

public section

/-! # Representations in a basis with fixed multiplication table -/

noncomputable section
namespace LeanK6.Power.Half.Double.Block
open Module LeanK6.GroundField
variable {K B J : Type*} [Field K] [Ring B] [Algebra K B] [Fintype J] {T : Table J}
variable (u : Basis J K B)

@[expose] def row : B →ₗ[K] J → K := u.equivFun.toLinearMap

theorem row_app (x : B) (j : J) : row u x j = u.coord j x := rfl

theorem row_unit (hu : Fits u T) : row u 1 = fun j => (T.unitCoeff j : K) := by
  funext j
  exact hu.1 j

theorem row_prod (hu : Fits u T) (x y : B) :
    prodCoeff T (row u x) (row u y) = row u (x*y) := by
  funext k
  have decomp (z : B) : z = ∑ i, u.coord i z • u i := (u.sum_repr _).symm
  simp only [prodCoeff,row_app]
  conv_rhs => rw [decomp x,decomp y]
  simp only [Finset.sum_mul,smul_mul_assoc]
  simp only [Finset.mul_sum,mul_smul_comm,Finset.smul_sum,map_sum,map_smul,smul_eq_mul,hu.2]

@[expose] def rep {V : Type*} [Fintype V] [DecidableEq V] (hu : Fits u T)
    (φ : B →ₐ[K] Matrix V V K) : Action T K V where
  mat j := φ (u j)
  unit := by
    have e : ∑ i, u.coord i 1 • u i = 1 := u.sum_repr _
    simpa only [map_sum,map_smul,map_one,hu.1] using congrArg φ e
  mul i j := by
    have e : ∑ k, u.coord k (u i*u j) • u k = u i*u j := u.sum_repr _
    simpa only [map_sum,map_smul,map_mul,hu.2] using (congrArg φ e).symm

theorem eval {V : Type*} [Fintype V] [DecidableEq V] (hu : Fits u T)
    (φ : B →ₐ[K] Matrix V V K) (z : B) :
    (rep u hu φ).eval (row u z) = φ z := by
  have e : ∑ i, u.coord i z • u i = z := u.sum_repr _
  have h := congrArg φ e
  simp only [map_sum,map_smul] at h
  exact h

end LeanK6.Power.Half.Double.Block
