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

public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Logic.Equiv.Option

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! The sign-corrected permutation representation on the special-linear
coordinate of the sphere model. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.Special
open Matrix
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false

variable {I : Type} [Fintype I] [DecidableEq I]

def permutationMatrix (σ : Equiv.Perm I) : Matrix I I ℂ :=
  Matrix.of fun i j => if i = σ j then 1 else 0

theorem permutation_one : permutationMatrix (1 : Equiv.Perm I) = 1 := by
  ext i j
  simp [permutationMatrix, Matrix.one_apply]

theorem permutation_mul (σ τ : Equiv.Perm I) :
    permutationMatrix (σ*τ) = permutationMatrix σ * permutationMatrix τ := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem (τ j) (Finset.mem_univ _)]
  · simp [permutationMatrix]
  · intro k _ h
    simp [permutationMatrix, h]

def signScalar (σ : Equiv.Perm I) : ℂ := (↑(Equiv.Perm.sign σ : ℤˣ) : ℤ)

@[simp] theorem sign_one : signScalar (1 : Equiv.Perm I) = 1 := by simp [signScalar]

theorem sign_mul (σ τ : Equiv.Perm I) : signScalar (σ*τ) = signScalar σ * signScalar τ := by
  simp [signScalar]

theorem sign_square (σ : Equiv.Perm I) : signScalar σ * signScalar σ = 1 := by
  have h : signScalar σ⁻¹ = signScalar σ := by simp [signScalar]
  calc
    _ = signScalar σ * signScalar σ⁻¹ := congrArg (signScalar σ * ·) h.symm
    _ = _ := by rw [←sign_mul,mul_inv_cancel,sign_one]

theorem permutation_det (σ : Equiv.Perm I) : (permutationMatrix σ).det = signScalar σ := by
  have h : permutationMatrix σ = (1 : Matrix I I ℂ).submatrix id σ := by
    ext i j
    simp [permutationMatrix, Matrix.one_apply]
  rw [h,Matrix.det_permute',Matrix.det_one,mul_one]
  rfl

theorem permutation_injective : Function.Injective (permutationMatrix : Equiv.Perm I → _) := by
  intro σ τ h
  ext j
  have e := congrArg (fun M : Matrix I I ℂ => M (σ j) j) h
  by_contra ne
  simp [permutationMatrix,ne] at e

def oneCell (a : ℂ) : Matrix PUnit PUnit ℂ := Matrix.of fun _ _ => a

@[simp] theorem oneCell_one : oneCell 1 = 1 := by
  ext i j
  simp [oneCell,Subsingleton.elim i j]

@[simp] theorem oneCell_mul (a b : ℂ) : oneCell a * oneCell b = oneCell (a*b) := by
  ext i j
  simp [oneCell,Matrix.mul_apply]

@[simp] theorem oneCell_det (a : ℂ) : (oneCell a).det = a := by
  rw [Matrix.det_eq_elem_of_subsingleton _ PUnit.unit]
  rfl

def signedBlock (σ : Equiv.Perm I) : Matrix (I ⊕ PUnit) (I ⊕ PUnit) ℂ :=
  Matrix.fromBlocks (permutationMatrix σ) 0 0 (oneCell (signScalar σ))

@[simp] theorem signedBlock_det (σ : Equiv.Perm I) : (signedBlock σ).det = 1 := by
  rw [signedBlock,Matrix.det_fromBlocks_zero₂₁,permutation_det,oneCell_det,sign_square]

@[simp] theorem signedBlock_one : signedBlock (1 : Equiv.Perm I) = 1 := by
  simp [signedBlock,permutation_one]

theorem signedBlock_mul (σ τ : Equiv.Perm I) : signedBlock (σ*τ) = signedBlock σ * signedBlock τ := by
  simp [signedBlock,Matrix.fromBlocks_multiply,permutation_mul,sign_mul]

def sign_embed : Equiv.Perm I →* Matrix.SpecialLinearGroup (Option I) ℂ where
  toFun σ := ⟨Matrix.reindexAlgEquiv ℂ ℂ (Equiv.optionEquivSumPUnit I).symm (signedBlock σ), by
    rw [Matrix.det_reindexAlgEquiv,signedBlock_det]⟩
  map_one' := Subtype.ext (by
    change Matrix.reindexAlgEquiv ℂ ℂ (Equiv.optionEquivSumPUnit I).symm (signedBlock 1) = 1
    rw [signedBlock_one,map_one])
  map_mul' σ τ := Subtype.ext (by
    let f : Matrix (I ⊕ PUnit.{1}) (I ⊕ PUnit.{1}) ℂ ≃ₐ[ℂ] Matrix (Option I) (Option I) ℂ :=
      Matrix.reindexAlgEquiv ℂ ℂ (Equiv.optionEquivSumPUnit I).symm
    change f (signedBlock (σ*τ)) = f (signedBlock σ) * f (signedBlock τ)
    rw [signedBlock_mul,map_mul])

@[simp] theorem sign_embed_some (σ : Equiv.Perm I) (i j : I) :
    sign_embed σ (some i) (some j) = permutationMatrix σ i j := rfl

@[simp] theorem sign_embed_none (σ : Equiv.Perm I) :
    sign_embed σ none none = signScalar σ := rfl

@[simp] theorem sign_embed_cross₁ (σ : Equiv.Perm I) (j : I) : sign_embed σ none (some j) = 0 := rfl

@[simp] theorem sign_embed_cross₂ (σ : Equiv.Perm I) (i : I) : sign_embed σ (some i) none = 0 := rfl

theorem sign_embed_injective : Function.Injective (sign_embed : Equiv.Perm I → _) := by
  intro σ τ h
  apply permutation_injective
  ext i j
  exact congrArg (fun M : Matrix.SpecialLinearGroup (Option I) ℂ => M (some i) (some j)) h

abbrev SL (I : Type) [Fintype I] [DecidableEq I] := Matrix.SpecialLinearGroup (Option I) ℂ

variable (P : Subgroup (Equiv.Perm I)) {F : Type} [MulAction P F]

@[instance_reducible] def diagonal : MulAction P (F × SL I) where
  smul p x := (p • x.1, sign_embed p.val * x.2)
  one_smul x := by
    change (1 • x.1, sign_embed (1 : Equiv.Perm I) * x.2) = x
    rw [one_smul,map_one,one_mul]
  mul_smul p q x := by
    change ((p*q) • x.1, sign_embed (p.val*q.val) * x.2) =
      (p • (q • x.1), sign_embed p.val * (sign_embed q.val * x.2))
    rw [SemigroupAction.mul_smul, map_mul, mul_assoc]

theorem diagonal_free (p : P) (x : F × SL I)
    (h : @SMul.smul P (F × SL I) (diagonal (F:=F) P).toSMul p x = x) :
    p = 1 := by
  have e : sign_embed p.val * x.2 = x.2 := congrArg Prod.snd h
  apply Subtype.ext
  apply sign_embed_injective
  change sign_embed p.val = sign_embed (1 : Equiv.Perm I)
  rw [map_one]
  exact mul_right_cancel (e.trans (one_mul _).symm)

theorem diagonal_continuous [TopologicalSpace F] [ContinuousConstSMul P F] (p : P) :
    Continuous (fun x : F × SL I => @SMul.smul P (F × SL I) (diagonal (F:=F) P).toSMul p x) :=
  by
    have h₁ : Continuous (fun x : F × SL I => p • x.1) :=
      (continuous_const_smul p).comp continuous_fst
    have h₂ : Continuous (fun x : F × SL I => sign_embed p.val * x.2) :=
      (continuous_const (y := sign_embed p.val)).mul continuous_snd
    exact h₁.prodMk h₂

end LeanK6.PeriodMaps.Sphere.Geo.Special
end
