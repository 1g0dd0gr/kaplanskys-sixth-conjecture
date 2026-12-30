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

public import Mathlib.RingTheory.MatrixAlgebra
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Matrix.Kronecker

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
open scoped TensorProduct Kronecker
namespace LeanK6.TensorHomCoordinates
variable {K : Type*} [Field K] {V W X Y : Type*}
    [Fintype V] [Fintype W] [Fintype X] [Fintype Y]
abbrev A := Matrix W V K
abbrev B := Matrix Y X K
abbrev D := Matrix (W × Y) (V × X) K

def coordEquiv : A (K := K) (V := V) (W := W) ⊗[K] B (K := K) (X := X) (Y := Y) ≃ₗ[K]
    D (K := K) (V := V) (W := W) (X := X) (Y := Y) := by
  classical
  exact (kroneckerTMulLinearEquiv W V Y X K K K K).trans
    (Algebra.TensorProduct.lid K K).toLinearEquiv.mapMatrix

@[simp] theorem coordEquiv_pure (a : A (K := K) (V := V) (W := W))
    (b : B (K := K) (X := X) (Y := Y)) :
    coordEquiv (a ⊗ₜ[K] b) = a ⊗ₖ b := rfl

variable (M : Submodule K (A (K := K) (V := V) (W := W)))
    (N : Submodule K (B (K := K) (X := X) (Y := Y)))

def embed : M ⊗[K] N →ₗ[K] D (K := K) (V := V) (W := W) (X := X) (Y := Y) :=
  coordEquiv.toLinearMap.comp (TensorProduct.map M.subtype N.subtype)

@[simp] theorem embed_pure (a : M) (b : N) :
    embed M N (a ⊗ₜ[K] b) = (a : Matrix W V K) ⊗ₖ (b : Matrix Y X K) := by
  simp [embed]

theorem embed_injective : Function.Injective (embed M N) := by
  obtain ⟨p,hp⟩ := M.subtype.exists_leftInverse_of_injective M.ker_subtype
  obtain ⟨q,hq⟩ := N.subtype.exists_leftInverse_of_injective N.ker_subtype
  have h : Function.LeftInverse (TensorProduct.map p q) (TensorProduct.map M.subtype N.subtype) := by
    intro z
    rw [TensorProduct.map_map, hp, hq, TensorProduct.map_id, LinearMap.id_apply]
  exact coordEquiv.injective.comp h.injective

def leftSlice (F : D (K := K) (V := V) (W := W) (X := X) (Y := Y)) (i : Y) (j : X) :
    Matrix W V K := Matrix.of (fun w v => F (w,i) (v,j))

def rightSlice (F : D (K := K) (V := V) (W := W) (X := X) (Y := Y)) (w : W) (v : V) :
    Matrix Y X K := Matrix.of (fun i j => F (w,i) (v,j))

omit [Fintype V] [Fintype W] [Fintype X] [Fintype Y] in
@[simp] theorem leftSlice_zero (i : Y) (j : X) :
    leftSlice (0 : Matrix (W × Y) (V × X) K) i j = 0 := rfl

omit [Fintype V] [Fintype W] [Fintype X] [Fintype Y] in
@[simp] theorem rightSlice_zero (w : W) (v : V) :
    rightSlice (0 : Matrix (W × Y) (V × X) K) w v = 0 := rfl

omit [Fintype V] [Fintype W] [Fintype X] [Fintype Y] in
@[simp] theorem leftSlice_add (F G : Matrix (W × Y) (V × X) K) (i : Y) (j : X) :
    leftSlice (F + G) i j = leftSlice F i j + leftSlice G i j := rfl

omit [Fintype V] [Fintype W] [Fintype X] [Fintype Y] in
@[simp] theorem rightSlice_add (F G : Matrix (W × Y) (V × X) K) (w : W) (v : V) :
    rightSlice (F + G) w v = rightSlice F w v + rightSlice G w v := rfl

variable {M N}

private theorem left_map (p : Matrix W V K →ₗ[K] Matrix W V K)
    (z : Matrix W V K ⊗[K] Matrix Y X K) (i : Y) (j : X) :
    leftSlice (coordEquiv (TensorProduct.map p LinearMap.id z)) i j =
    p (leftSlice (coordEquiv z) i j) := by
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    have h (a : Matrix W V K) : leftSlice (a ⊗ₖ b) i j = b i j • a := by
      ext w v
      exact mul_comm _ _
    simp [h]
  | add a b ha hb =>
    simp only [map_add, leftSlice_add, ha, hb]

private theorem right_map (q : Matrix Y X K →ₗ[K] Matrix Y X K)
    (z : Matrix W V K ⊗[K] Matrix Y X K) (w : W) (v : V) :
    rightSlice (coordEquiv (TensorProduct.map LinearMap.id q z)) w v =
    q (rightSlice (coordEquiv z) w v) := by
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    have h (b : Matrix Y X K) : rightSlice (a ⊗ₖ b) w v = a w v • b := by rfl
    simp [h]
  | add a b ha hb =>
    simp only [map_add, rightSlice_add, ha, hb]

theorem mem_range (F : D (K := K) (V := V) (W := W) (X := X) (Y := Y)) :
    F ∈ LinearMap.range (embed M N) ↔
      (∀ i j, leftSlice F i j ∈ M) ∧ (∀ w v, rightSlice F w v ∈ N) := by
  constructor
  · rintro ⟨z,rfl⟩
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      rw [embed_pure]
      constructor
      · intro i j
        have h : leftSlice ((a : Matrix W V K) ⊗ₖ (b : Matrix Y X K)) i j =
            (b : Matrix Y X K) i j • (a : Matrix W V K) := by
          ext w v
          exact mul_comm _ _
        rw [h]
        exact M.smul_mem _ a.property
      · intro w v
        exact N.smul_mem ((a : Matrix W V K) w v) b.property
    | add a b ha hb =>
      simpa only [map_add,leftSlice_add,rightSlice_add] using
        (show (∀ i j, leftSlice (embed M N a) i j + leftSlice (embed M N b) i j ∈ M) ∧
            (∀ w v, rightSlice (embed M N a) w v + rightSlice (embed M N b) w v ∈ N) from
          ⟨fun i j => M.add_mem (ha.1 i j) (hb.1 i j),
            fun w v => N.add_mem (ha.2 w v) (hb.2 w v)⟩)
  · rintro ⟨hM,hN⟩
    obtain ⟨p,hp⟩ := M.subtype.exists_leftInverse_of_injective M.ker_subtype
    obtain ⟨q,hq⟩ := N.subtype.exists_leftInverse_of_injective N.ker_subtype
    let z := coordEquiv.symm F
    let p' := M.subtype.comp p
    let q' := N.subtype.comp q
    have hp' : ∀ i j, p' (leftSlice F i j) = leftSlice F i j := by
      intro i j
      let v : M := ⟨leftSlice F i j,hM i j⟩
      have h := congrArg M.subtype (LinearMap.congr_fun hp v)
      exact h
    have hq' : ∀ w v, q' (rightSlice F w v) = rightSlice F w v := by
      intro w v
      let a : N := ⟨rightSlice F w v,hN w v⟩
      have h := congrArg N.subtype (LinearMap.congr_fun hq a)
      exact h
    have hm : TensorProduct.map p' LinearMap.id z = z := by
      apply coordEquiv.injective
      ext ⟨w,i⟩ ⟨v,j⟩
      have h := (left_map p' z i j).trans (by simpa [z] using hp' i j)
      simpa only [z, LinearEquiv.apply_symm_apply, leftSlice, Matrix.of_apply] using
        congrFun (congrFun h w) v
    have hn : TensorProduct.map LinearMap.id q' z = z := by
      apply coordEquiv.injective
      ext ⟨w,i⟩ ⟨v,j⟩
      have h := (right_map q' z w v).trans (by simpa [z] using hq' w v)
      simpa only [z, LinearEquiv.apply_symm_apply, rightSlice, Matrix.of_apply] using
        congrFun (congrFun h i) j
    refine ⟨TensorProduct.map p q z,?_⟩
    change coordEquiv (TensorProduct.map M.subtype N.subtype (TensorProduct.map p q z)) = F
    rw [TensorProduct.map_map]
    have h : TensorProduct.map p' q' z =
        TensorProduct.map p' LinearMap.id (TensorProduct.map LinearMap.id q' z) := by
      rw [TensorProduct.map_map,LinearMap.comp_id,LinearMap.id_comp]
    change coordEquiv (TensorProduct.map p' q' z) = F
    rw [h,hn,hm]
    exact coordEquiv.apply_symm_apply F


end LeanK6.TensorHomCoordinates
