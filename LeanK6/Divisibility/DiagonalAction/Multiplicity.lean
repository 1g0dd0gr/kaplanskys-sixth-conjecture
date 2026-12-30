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
public import LeanK6.Divisibility.TensorProducts.TensorIntertwiners
public import LeanK6.Algebra.Splittings.TracePerfect
public import LeanK6.Algebra.Antipode.TraceDualSum

@[expose] public section
noncomputable section
namespace LeanK6.Divisibility.EndComparison
open LeanK6.GroundField Module Matrix LeanK6.Power.Half
open LeanK6.TraceBounds LeanK6.TracePairing LeanK6.LocalBridge
open scoped Kronecker TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 580000
set_option maxRecDepth 4500

variable {K : Type} [Field K] {n : ℕ} {d m : Fin n → ℕ}

section Blocks

local notation "V₀" => actionOnBlocks K d m
local notation "E₀" => arrows (actionOnBlocks K d m) (actionOnBlocks K d m)

def inclusion (K : Type) [Field K] (d m : Fin n → ℕ) :
    Blocks (SimpleCoord m) K →ₗ[K] arrows (actionOnBlocks K d m) (actionOnBlocks K d m) where
  toFun f := ⟨amplify (SimpleCoord d) f,fun a => (rho_commute m a f).symm⟩
  map_add' f g := Subtype.ext (Matrix.blockDiagonal'_add (fun z : Sigma (SimpleCoord d) => f z.1)
    (fun z => g z.1))
  map_smul' c f := Subtype.ext (Matrix.blockDiagonal'_smul c (fun z : Sigma (SimpleCoord d) => f z.1))

variable (hd : ∀ i, NeZero (d i))
local notation "I₀" => injCol (Copies d m) K

def multiplicities (f : E₀) : Blocks (SimpleCoord m) K :=
  fun i => (I₀ ⟨i,anchor hd i⟩)ᵀ * f.val * I₀ ⟨i,anchor hd i⟩

theorem compress_inclusion (f : Blocks (SimpleCoord m) K) :
    multiplicities hd (inclusion K d m f) = f := by
  funext i
  change (I₀ ⟨i,anchor hd i⟩)ᵀ * blockDiagonal' (fun z : Sigma (SimpleCoord d) => f z.1) *
    I₀ ⟨i,anchor hd i⟩ = _
  rw [Matrix.mul_assoc,block_injCol,← Matrix.mul_assoc]
  rw [show (I₀ ⟨i,anchor hd i⟩)ᵀ * I₀ ⟨i,anchor hd i⟩ = 1 from incl_leftInverse _,
    Matrix.one_mul]

theorem recover (f : E₀) :
    inclusion K d m (multiplicities hd f) = f := by
  apply Subtype.ext
  have col (z : Sigma (SimpleCoord d)) : f.val * I₀ z = I₀ z * multiplicities hd f z.1 := by
    rcases z with ⟨i,s⟩
    have e := f.property ⟨i,s,anchor hd i⟩
    change f.val * (I₀ ⟨i,s⟩ * (I₀ ⟨i,anchor hd i⟩)ᵀ) =
      (I₀ ⟨i,s⟩ * (I₀ ⟨i,anchor hd i⟩)ᵀ) * f.val at e
    have h := congrArg (· * I₀ ⟨i,anchor hd i⟩) e
    simp only [Matrix.mul_assoc,injCol,incl_leftInverse,Matrix.mul_one] at h
    simpa only [multiplicities,Matrix.mul_assoc,injCol] using h
  let T := (inclusion K d m (multiplicities hd f)).val
  change T = f.val
  calc
    _ = T * (∑ z, I₀ z * (I₀ z)ᵀ) := by rw [injCol_basis, Matrix.mul_one]
    _ = f.val * (∑ z, I₀ z * (I₀ z)ᵀ) := by
      rw [Matrix.mul_sum,Matrix.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc,col]
      exact congrArg (· * (I₀ z)ᵀ)
        (block_injCol (fun t : Sigma (SimpleCoord d) => multiplicities hd f t.1) z)
    _ = _ := by rw [injCol_basis, Matrix.mul_one]

def endomorphisms (A : Action (matrixTable d) K (Coord d m)) :
    Subalgebra K (Matrix (Coord d m) (Coord d m) K) where
  carrier := arrows A A
  mul_mem' := arrows.comp
  one_mem' := arrows.ident A
  add_mem' := (arrows A A).add_mem
  zero_mem' := (arrows A A).zero_mem
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (arrows A A).smul_mem c (arrows.ident A)

def blockAlgEquiv (K : Type) [Field K] (m : Fin n → ℕ) :
    Blocks (SimpleCoord m) K ≃ₐ[K] endomorphisms (actionOnBlocks K d m) := by
  let E : Blocks (SimpleCoord m) K ≃ₗ[K] endomorphisms (actionOnBlocks K d m) := {
    toLinearMap := inclusion K d m
    invFun := multiplicities hd
    left_inv := compress_inclusion hd
    right_inv := recover hd
  }
  refine AlgEquiv.ofLinearEquiv E fun f g => ?_
  exact Subtype.ext (Matrix.blockDiagonal'_mul
    (fun z : Sigma (SimpleCoord d) => f z.1) (fun z => g z.1))

def blockEquiv (K : Type) [Field K] (m : Fin n → ℕ) :
    Blocks (SimpleCoord m) K ≃ₗ[K] arrows (actionOnBlocks K d m) (actionOnBlocks K d m) :=
  (blockAlgEquiv hd K m).toLinearEquiv

theorem blockEquiv_apply (f : Blocks (SimpleCoord m) K) :
    (blockEquiv hd K m f).val = amplify (SimpleCoord d) f := rfl

end Blocks

end LeanK6.Divisibility.EndComparison
end
