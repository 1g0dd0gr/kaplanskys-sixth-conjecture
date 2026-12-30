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

public import LeanK6.Algebra.GroundField
public import Mathlib.RingTheory.TensorProduct.Pi
public import Mathlib.RingTheory.MatrixAlgebra
public import Mathlib.LinearAlgebra.Matrix.Reindex

@[expose] public section

noncomputable section
open scoped TensorProduct Kronecker
open Algebra.TensorProduct
namespace LeanK6.GroundField
variable (K : Type*) [Field K]
variable {n m : ℕ} (d : Fin n → ℕ) (f : Fin m → ℕ)
local notation "A" => fun i => Matrix (Fin (d i)) (Fin (d i)) K
local notation "B" => fun j => Matrix (Fin (f j)) (Fin (f j)) K

def repackage {C : Fin n × Fin m → Type*} [∀ p, Semiring (C p)]
    [∀ p, Algebra K (C p)] :
    ((j : Fin m) → (i : Fin n) → C (i,j)) ≃ₐ[K] ((p : Fin n × Fin m) → C p) where
  toFun z p := z p.2 p.1
  invFun z j i := z (i,j)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl

def splitTensorPairs :
    SplitAlg K d ⊗[K] SplitAlg K f ≃ₐ[K]
       ((p : Fin n × Fin m) →
         Matrix (Fin (d p.1) × Fin (f p.2)) (Fin (d p.1) × Fin (f p.2)) K) :=
  (piRight K K (SplitAlg K d) B).trans <|
    (AlgEquiv.piCongrRight (fun j =>
      (Algebra.TensorProduct.comm K (SplitAlg K d) (B j)).trans <|
      (piRight K K (B j) A).trans <|
      AlgEquiv.piCongrRight (fun i =>
        (Algebra.TensorProduct.comm K (B j) (A i)).trans <|
        (Matrix.kroneckerTMulAlgEquiv (Fin (d i)) (Fin (f j)) K K K K).trans
          ((Algebra.TensorProduct.lid K K).mapMatrix)))).trans (repackage K (C := fun p => Matrix (Fin (d p.1) × Fin (f p.2)) (Fin (d p.1) × Fin (f p.2)) K))

@[simp] theorem splitTensorPairs_tmul (x : SplitAlg K d) (y : SplitAlg K f)
    (p : Fin n × Fin m) (i j : Fin (d p.1) × Fin (f p.2)) :
    splitTensorPairs K d f (x ⊗ₜ[K] y) p i j = x p.1 i.1 j.1 * y p.2 i.2 j.2 := by
  rfl

def tensorSizes (i : Fin (n*m)) : ℕ :=
  d ((finProdFinEquiv : Fin n × Fin m ≃ Fin (n*m)).symm i).1 *
  f ((finProdFinEquiv : Fin n × Fin m ≃ Fin (n*m)).symm i).2

def splitTensor :
    SplitAlg K d ⊗[K] SplitAlg K f ≃ₐ[K] SplitAlg K (tensorSizes d f) :=
  (splitTensorPairs K d f).trans <|
    (AlgEquiv.piCongrLeft' (R := K) (fun p : Fin n × Fin m =>
      Matrix (Fin (d p.1) × Fin (f p.2)) (Fin (d p.1) × Fin (f p.2)) K)
      finProdFinEquiv).trans <|
      AlgEquiv.piCongrRight (fun _ => Matrix.reindexAlgEquiv K K finProdFinEquiv)

def tensorOfSplit {H J : Type*} [Ring H] [Ring J] [Algebra K H] [Algebra K J]
    (a : H ≃ₐ[K] SplitAlg K d) (b : J ≃ₐ[K] SplitAlg K f) :
    H ⊗[K] J ≃ₐ[K] SplitAlg K (tensorSizes d f) :=
  (Algebra.TensorProduct.congr a b).trans (splitTensor K d f)

@[simp] theorem tensorOfSplit_tmul {H J : Type*} [Ring H] [Ring J]
    [Algebra K H] [Algebra K J] (a : H ≃ₐ[K] SplitAlg K d) (b : J ≃ₐ[K] SplitAlg K f)
    (x : H) (y : J) (p : Fin (n*m)) (i j : Fin (tensorSizes d f p)) :
    let k := (finProdFinEquiv : Fin n × Fin m ≃ Fin (n*m)).symm p
    let u := (finProdFinEquiv : Fin (d k.1) × Fin (f k.2) ≃ Fin (d k.1 * f k.2)).symm i
    let v := (finProdFinEquiv : Fin (d k.1) × Fin (f k.2) ≃ Fin (d k.1 * f k.2)).symm j
    tensorOfSplit K d f a b (x ⊗ₜ[K] y) p i j =
      a x k.1 u.1 v.1 * b y k.2 u.2 v.2 := by
  rfl

theorem tensorOfSplit_block {H J : Type*} [Ring H] [Ring J] [Algebra K H] [Algebra K J]
    (a : H ≃ₐ[K] SplitAlg K d) (b : J ≃ₐ[K] SplitAlg K f) (p : Fin (n*m)) :
    ∃ k : Fin n × Fin m, ∃ z : Fin (tensorSizes d f p) ≃ Fin (d k.1) × Fin (f k.2),
      ∀ x y, tensorOfSplit K d f a b (x ⊗ₜ[K] y) p =
        ((a x k.1) ⊗ₖ (b y k.2)).submatrix z z := by
  refine ⟨(finProdFinEquiv : Fin n × Fin m ≃ Fin (n*m)).symm p,
    finProdFinEquiv.symm, fun x y => ?_⟩
  rfl

instance tensorSizes_neZero [∀ i, NeZero (d i)] [∀ j, NeZero (f j)] (p : Fin (n*m)) :
    NeZero (tensorSizes d f p) := by
  unfold tensorSizes
  infer_instance


end LeanK6.GroundField
