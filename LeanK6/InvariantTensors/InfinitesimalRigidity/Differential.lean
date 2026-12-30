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

public import LeanK6.InvariantTensors.InfinitesimalRigidity.Coordinates
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! # The differential of a matrix action -/
@[expose] public section
noncomputable section
namespace LeanK6.Rigidity
open Matrix
open scoped Kronecker

variable {k A I J B : Type*} [Field k] [CommRing A] [Algebra k A]
    {φ : A →ₐ[k] k} {D : A →ₗ[k] k}

theorem DerivationRules.matrix_mul (hd : DerivationRules φ D) [Fintype B]
    (U : Matrix I B A) (V : Matrix B J A) :
    (U * V).map D = U.map D * V.map φ + U.map φ * V.map D := by
  ext i j
  unfold DerivationRules at hd
  simp only [map_apply,Matrix.mul_apply,map_sum,hd,Finset.sum_add_distrib,Matrix.add_apply]

theorem DerivationRules.kronecker (hd : DerivationRules φ D)
    {I' J' : Type*} (U : Matrix I J A) (V : Matrix I' J' A) :
    (U ⊗ₖ V).map D = U.map D ⊗ₖ V.map φ + U.map φ ⊗ₖ V.map D := by
  ext i j
  exact hd _ _

theorem image_mul [Fintype B] {R : Type*} [CommRing R] (f : A →+* R)
    (U : Matrix I B A) (V : Matrix B J A) :
    (U * V).map f = U.map f * V.map f := by
  ext i j
  simp only [map_apply,Matrix.mul_apply,map_sum,map_mul]

theorem image_kronecker {R : Type*} [CommRing R] (f : A →+* R)
    {I' J' : Type*} (U : Matrix I J A) (V : Matrix I' J' A) :
    (U ⊗ₖ V).map f = U.map f ⊗ₖ V.map f := by
  ext i j
  exact map_mul f _ _

theorem image_identity {R : Type*} [CommRing R] [DecidableEq I] (f : A →+* R) :
    (1 : Matrix I I A).map f = 1 := by
  ext i j
  simp only [map_apply,Matrix.one_apply,apply_ite f,map_one,map_zero]

theorem DerivationRules.identity (hd : DerivationRules φ D) [DecidableEq I] :
    (1 : Matrix I I A).map D = 0 := by
  ext i j
  simp only [map_apply,Matrix.one_apply,apply_ite D,hd.one,map_zero,ite_self,Matrix.zero_apply]

theorem DerivationRules.constant (hd : DerivationRules φ D) (U : Matrix I J k) :
    (U.map (algebraMap k A)).map D = 0 := Matrix.ext fun _ _ => hd.scalar _

theorem image_constant (φ : A →ₐ[k] k) (U : Matrix I J k) :
    (U.map (algebraMap k A)).map φ = U := Matrix.ext fun _ _ => φ.commutes _

/-- Differentiating the intertwining equation, the logarithmic
derivatives of both actions are intertwined by the same isomorphism. -/
theorem DerivationRules.intertwine (hd : DerivationRules φ D) [Fintype I] [Fintype J]
    (L : Matrix I I A) (R : Matrix J J A) (M : Matrix J I k)
    (L' : Matrix I I k) (R' : Matrix J J k)
    (h : R * M.map (algebraMap k A) = M.map (algebraMap k A) * L)
    (h' : R' * M = M * L') :
    R.map D * R' * M = M * (L.map D * L') := by
  have he := congrArg (fun Y => Matrix.map Y D) h
  rw [hd.matrix_mul,hd.matrix_mul,hd.constant,image_constant,
    Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add] at he
  rw [Matrix.mul_assoc,h',← Matrix.mul_assoc,he,Matrix.mul_assoc]

theorem DerivationRules.inverse (hd : DerivationRules φ D) [Fintype I] [DecidableEq I]
    (U V : Matrix I I A) (h : V * U = 1)
    (hu : U.map φ * V.map φ = 1) (hv : V.map φ * U.map φ = 1) (z : k) (hz : U.map D = z • U.map φ) :
    V.map D = (-z) • V.map φ := by
  have he := congrArg (fun Y => Matrix.map Y D) h
  rw [hd.matrix_mul,hd.identity,hz,Matrix.mul_smul] at he
  rw [hv] at he
  calc
    V.map D = (V.map D * U.map φ) * V.map φ := by rw [Matrix.mul_assoc,hu,Matrix.mul_one]
    _ = (-z) • V.map φ := by
      rw [eq_neg_of_add_eq_zero_left he,neg_smul,Matrix.neg_mul,Matrix.smul_mul,Matrix.one_mul]

end LeanK6.Rigidity
