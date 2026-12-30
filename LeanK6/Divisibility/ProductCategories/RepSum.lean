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
public import LeanK6.Divisibility.ProductCategories.Ordinary

@[expose] public section
noncomputable section
namespace LeanK6.Divisibility.ProductCenter
open CategoryTheory CategoryTheory.Limits
open LeanK6.GroundField Module LeanK6.Power.Half LeanK6.Power.Half.Double
open LeanK6.IntegralTensors.RegularMeridian
open LeanK6.Statements.Fusion LeanK6.TraceBounds.External General
open scoped Kronecker

set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 5800
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 140000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace RepSum

variable {K H : Type} [Field K] [Ring H] [HopfAlgebra K H]
  {I : Type} [Fintype I] [DecidableEq I] (X : I → RepCat K H)

def sumRep : RepCat K H where
  V := Σ i, (X i).V
  ρ := {
    toFun := fun r => Matrix.blockDiagonal' fun i => (X i).ρ r
    map_one' := by simp only [map_one]; exact Matrix.blockDiagonal'_one
    map_mul' a b := by simp only [map_mul]; exact Matrix.blockDiagonal'_mul _ _
    map_zero' := by simp only [map_zero]; exact Matrix.blockDiagonal'_zero
    map_add' a b := by simp only [map_add]; exact Matrix.blockDiagonal'_add _ _
    commutes' r := by
      simp only [Algebra.algebraMap_eq_smul_one,map_smul,map_one]
      exact (Matrix.blockDiagonal'_smul r (1 : ∀ i, Matrix (X i).V (X i).V K)).trans
        (congrArg (r • ·) Matrix.blockDiagonal'_one) }

def inc (i : I) : Matrix (Σ i, (X i).V) (X i).V K :=
  Matrix.of fun z a => if z = ⟨i,a⟩ then 1 else 0

def proj (i : I) : Matrix (X i).V (Σ i, (X i).V) K := (inc X i).transpose

def injection (i : I) : X i ⟶ sumRep X :=
  RepCat.ofMat (inc X i) (by
    intro r
    change Matrix.blockDiagonal' (fun j => (X j).ρ r) * inc X i = inc X i * (X i).ρ r
    ext ⟨j,a⟩ b
    by_cases h : j = i
    · subst j
      simp [inc,Matrix.mul_apply,Matrix.blockDiagonal'_apply]
    · simp [inc,Matrix.mul_apply,Matrix.blockDiagonal'_apply,h])

def projection (i : I) : sumRep X ⟶ X i :=
  RepCat.ofMat (proj X i) (by
    intro r
    change (X i).ρ r * proj X i = proj X i * Matrix.blockDiagonal' (fun j => (X j).ρ r)
    ext a ⟨j,b⟩
    calc
      _ = Matrix.blockDiagonal' (fun j => (X j).ρ r) ⟨i,a⟩ ⟨j,b⟩ := by
        by_cases h : i = j
        · subst j
          simp [proj,inc,Matrix.mul_apply]
        · simp [proj,inc,Matrix.mul_apply,Matrix.blockDiagonal'_apply,h,Ne.symm h]
      _ = _ := by simp [proj,inc,Matrix.mul_apply])

def cone : Bicone X where
  pt := sumRep X
  π := projection X
  ι := injection X
  ι_π := by
    intro i j
    by_cases h : i = j
    · subst j
      rw [dite_eq_left rfl,eqToHom_refl]
      apply RepCat.hom_ext
      change proj X i * inc X i = 1
      ext a b
      simp [proj,inc,Matrix.mul_apply,Matrix.one_apply,Function.swap,eq_comm]
    · rw [dite_eq_right h]
      apply RepCat.hom_ext
      change proj X j * inc X i = 0
      ext a b
      simp [proj,inc,Matrix.mul_apply,Function.swap,h]

theorem total :
    ∑ i, inc X i * proj X i = 1 := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.mul_apply, inc, proj, Matrix.of_apply, Matrix.transpose_apply]
  have h := Fintype.sum_sigma (fun z : Σ i, (X i).V =>
    (if a = z then (1 : K) else 0) * (if b = z then (1 : K) else 0))
  rw [← h]
  simp [Matrix.one_apply]

theorem hasBiproduct : HasBiproduct X := by
  apply hasBiproduct_of_total (cone X)
  apply RepCat.hom_ext
  rw [RepCat.mat_sum,RepCat.mat_id]
  exact total X

end RepSum

theorem repSums (K H : Type) [Field K] [Ring H] [HopfAlgebra K H] :
    HasFiniteBiproducts (RepCat K H) where
  out _ := {has_biproduct := RepSum.hasBiproduct}

end LeanK6.Divisibility.ProductCenter
end
