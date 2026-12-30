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

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import LeanK6.Algebra.Splittings.Intertwiner
public import LeanK6.Algebra.Splittings.TracePerfect

public section

/-! # The trace pairing in the multiplicity bases -/

noncomputable section
namespace LeanK6.TraceBounds.Center

open Module Matrix LeanK6.Power.Half LeanK6.GroundField

variable {K X Y : Type*} [Field K] [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
  {k : ℕ}

@[expose] def weighted (b : Basis (Fin k) K X) (a : Basis (Fin k) K Y) (q : K) (hq : q ≠ 0) :
    Y ≃ₗ[K] Dual K X :=
  (a.equiv b.dualBasis (Equiv.refl _)).trans (LinearEquiv.smulOfNeZero K _ q hq)

theorem weighted_row (b : Basis (Fin k) K X) (a : Basis (Fin k) K Y) (q : K) (hq : q ≠ 0)
    (i : Fin k) : weighted b a q hq (a i) = q • b.dualBasis i := by
  rw [weighted,LinearEquiv.trans_apply,Basis.equiv_apply]
  rfl

theorem weighted_eval (b : Basis (Fin k) K X) (a : Basis (Fin k) K Y) (q : K) (hq : q ≠ 0)
    (i j : Fin k) : weighted b a q hq (a i) (b j) = if i = j then q else 0 := by
  rw [weighted_row,LinearMap.smul_apply,Basis.dualBasis_apply_self]
  simp [smul_eq_mul,mul_ite,eq_comm]

variable [CharZero K] {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
  {V : Type*} [Fintype V] [DecidableEq V]
  (R : Action (matrixTable d) K V) (D : ∀ a, Cut (R.pieces.E a)) (i : Fin n)
  (b : Basis (Fin (D i).rank) K X) (a : Basis (Fin (D i).rank) K Y)

/-- The weight equals
the dimension of the selected simple. -/
theorem trace_unit (l r : Fin (D i).rank) :
    weighted b a (d i : K) (Nat.cast_ne_zero.mpr (NeZero.ne _)) (a l) (b r) =
      Matrix.trace (row R D ⟨i,l⟩ * col R D ⟨i,r⟩) := by
  rw [weighted_eval,row_col]
  split <;> simp

@[expose] def colOf (x : X) : Matrix V (Fin (d i)) K :=
  ∑ j, b.coord j x • col R D ⟨i,j⟩

@[expose] def rowOf (y : Y) : Matrix (Fin (d i)) V K :=
  ∑ j, a.coord j y • row R D ⟨i,j⟩

theorem trace_pairing (y : Y) (x : X) :
    weighted b a (d i : K) (Nat.cast_ne_zero.mpr (NeZero.ne _)) y x =
    Matrix.trace (rowOf R D i a y * colOf R D i b x) := by
  have hy : y = ∑ l, a.coord l y • a l := (a.sum_repr _).symm
  have hx : x = ∑ r, b.coord r x • b r := (b.sum_repr _).symm
  conv_lhs => rw [hy,hx]
  simp only [rowOf,colOf,Matrix.sum_mul,Matrix.smul_mul,Matrix.trace_sum,Matrix.trace_smul,
    map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply]
  simp only [Matrix.mul_sum,Matrix.mul_smul,Matrix.trace_sum,Matrix.trace_smul,
    smul_eq_mul,trace_unit,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end LeanK6.TraceBounds.Center

/-!
# Bases of the central Hom spaces (§6.1)

The matrix-unit columns and rows in the endpoint tower are full bases of the two
opposite Hom spaces. Their pairing is the ordinary trace.
-/
noncomputable section
namespace LeanK6.Power.Half.Split
open Matrix Module LeanK6.GroundField LeanK6.TraceBounds.Center

variable {K : Type*} [Field K] {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
    {V : Type*} [Fintype V] [DecidableEq V]
    (R : Action (matrixTable d) K V) (D : ∀ a, Cut (R.pieces.E a)) (i : Fin n)

abbrev Columns := arrows (scalarUnit K d i) R
abbrev Rows := arrows R (scalarUnit K d i)

@[expose] def incl (a : Fin (D i).rank) : Columns R i := ⟨col R D ⟨i,a⟩,col_mem R D _⟩
@[expose] def proj (a : Fin (D i).rank) : Rows R i := ⟨row R D ⟨i,a⟩,row_mem R D _⟩

@[expose] def colCoord : Columns R i →ₗ[K] Fin (D i).rank → K where
  toFun f a := (row R D ⟨i,a⟩ * f.val) 0 0
  map_add' f g := by ext; simp [Matrix.mul_add]
  map_smul' c f := by ext; simp [Matrix.mul_smul]

@[expose] def rowCoord : Rows R i →ₗ[K] Fin (D i).rank → K where
  toFun f a := (f.val * col R D ⟨i,a⟩) 0 0
  map_add' f g := by ext; simp [Matrix.add_mul]
  map_smul' c f := by ext; simp [Matrix.smul_mul]

theorem colCoord_incl (a b : Fin (D i).rank) :
    colCoord R D i (incl R D i a) b = if a = b then 1 else 0 := by
  change (row R D ⟨i,b⟩ * col R D ⟨i,a⟩) 0 0 = _
  rw [row_col]; split <;> simp_all [eq_comm]

theorem rowCoord_proj (a b : Fin (D i).rank) :
    rowCoord R D i (proj R D i a) b = if a = b then 1 else 0 := by
  change (row R D ⟨i,a⟩ * col R D ⟨i,b⟩) 0 0 = _
  rw [row_col]; split <;> simp_all

theorem col_expansion (f : Columns R i) :
    ∑ a, colCoord R D i f a • incl R D i a = f := by
  apply Subtype.ext
  rw [Submodule.coe_sum]
  change ∑ a, colCoord R D i f a • col R D ⟨i,a⟩ = f.val
  conv_rhs => rw [← Matrix.one_mul f.val,← total R D,Matrix.sum_mul,Fintype.sum_sigma]
  rw [Fintype.sum_eq_single i]
  · refine Finset.sum_congr rfl fun a _ => ?_
    have h := schur (arrows.comp (row_mem R D ⟨i,a⟩) f.property)
    rw [Matrix.mul_assoc,h,Matrix.mul_smul,Matrix.mul_one]
    rfl
  · intro j hj
    apply Finset.sum_eq_zero
    intro a _
    have h := schur_off (Ne.symm hj) (arrows.comp (row_mem R D ⟨j,a⟩) f.property)
    rw [Matrix.mul_assoc,h,Matrix.mul_zero]

theorem row_expansion (f : Rows R i) :
    ∑ a, rowCoord R D i f a • proj R D i a = f := by
  apply Subtype.ext
  rw [Submodule.coe_sum]
  change ∑ a, rowCoord R D i f a • row R D ⟨i,a⟩ = f.val
  conv_rhs => rw [← Matrix.mul_one f.val,← total R D,Matrix.mul_sum,Fintype.sum_sigma]
  rw [Fintype.sum_eq_single i]
  · refine Finset.sum_congr rfl fun a _ => ?_
    have h := schur (arrows.comp f.property (col_mem R D ⟨i,a⟩))
    rw [← Matrix.mul_assoc,h,Matrix.smul_mul,Matrix.one_mul]
    rfl
  · intro j hj
    apply Finset.sum_eq_zero
    intro a _
    have h := schur_off hj (arrows.comp f.property (col_mem R D ⟨j,a⟩))
    rw [← Matrix.mul_assoc,h,Matrix.zero_mul]

@[expose] def colEquiv : Columns R i ≃ₗ[K] (Fin (D i).rank → K) where
  toLinearMap := colCoord R D i
  invFun c := ∑ a, c a • incl R D i a
  left_inv := col_expansion R D i
  right_inv := by intro c; ext; simp [map_sum,colCoord_incl]

@[expose] def rowEquiv : Rows R i ≃ₗ[K] (Fin (D i).rank → K) where
  toLinearMap := rowCoord R D i
  invFun c := ∑ a, c a • proj R D i a
  left_inv := row_expansion R D i
  right_inv := by intro c; ext; simp [map_sum,rowCoord_proj]

@[expose] def colBasis := Basis.ofEquivFun (colEquiv R D i)
@[expose] def rowBasis := Basis.ofEquivFun (rowEquiv R D i)

theorem col_repr (f : Columns R i) (a : Fin (D i).rank) :
    (colBasis R D i).repr f a = (row R D ⟨i,a⟩ * f.val) 0 0 := by
  rw [colBasis,Basis.ofEquivFun_repr_apply]; rfl

theorem row_repr (f : Rows R i) (a : Fin (D i).rank) :
    (rowBasis R D i).repr f a = (f.val * col R D ⟨i,a⟩) 0 0 := by
  rw [rowBasis,Basis.ofEquivFun_repr_apply]; rfl

theorem colBasis_apply (a : Fin (D i).rank) :
    colBasis R D i a = incl R D i a := by
  apply (colBasis R D i).repr.injective
  ext b
  rw [Basis.repr_self_apply,col_repr]
  exact (colCoord_incl R D i a b).symm

theorem rowBasis_apply (a : Fin (D i).rank) :
    rowBasis R D i a = proj R D i a := by
  apply (rowBasis R D i).repr.injective
  ext b
  rw [Basis.repr_self_apply,row_repr]
  exact (rowCoord_proj R D i a b).symm

theorem col_reconstruct (f : Columns R i) :
    colOf R D i (colBasis R D i) f = f.val := by
  have h := congrArg Subtype.val ((colBasis R D i).sum_repr f)
  simp only [Submodule.coe_sum,colBasis_apply,Submodule.coe_smul,incl] at h
  exact h

theorem row_reconstruct (f : Rows R i) :
    rowOf R D i (rowBasis R D i) f = f.val := by
  have h := congrArg Subtype.val ((rowBasis R D i).sum_repr f)
  simp only [Submodule.coe_sum,rowBasis_apply,Submodule.coe_smul,proj] at h
  exact h

variable [CharZero K]

@[expose] def traceEquiv : Rows R i ≃ₗ[K] Dual K (Columns R i) :=
  weighted (colBasis R D i) (rowBasis R D i) (d i : K) (Nat.cast_ne_zero.mpr (NeZero.ne _))

theorem trace_apply (f : Rows R i) (g : Columns R i) :
    traceEquiv R D i f g = Matrix.trace (f.val * g.val) := by
  rw [traceEquiv,trace_pairing,row_reconstruct,col_reconstruct]

/-- The pairing defined in multiplicity bases is the intrinsic trace pairing. -/
theorem traceEquiv_eq_tracePerfect :
    traceEquiv R D i = arrows.tracePerfect (scalarUnit K d i) R := by
  ext f g
  exact trace_apply R D i f g

/-- Changing all the projector splittings preserves the row-column pairing. -/
theorem traceEquiv_independent (E : ∀ a, Cut (R.pieces.E a)) :
    traceEquiv R D i = traceEquiv R E i := by
  rw [traceEquiv_eq_tracePerfect, traceEquiv_eq_tracePerfect]

end LeanK6.Power.Half.Split
