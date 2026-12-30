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

public import LeanK6.LinkInvariants.RibbonTangles.BraidClosure.Interchange

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Changing simple summand coordinates in the signed calculus (§5.2) -/

noncomputable section
namespace LeanK6.Ribbon
open LeanK6.GroundField LeanK6.ColoredSpheres.Braid LeanK6.IntegralTensors.RegularMeridian
open BraidClosure Module Matrix
open scoped Kronecker TensorProduct

set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 5200

variable {K J : Type} [Field K] [Ring J] [HopfAlgebra K J]
    {n : ℕ} {d : Fin n → ℕ} {ρ : J ≃ₐ[K] SplitAlg K d}
    {T : Crossing K J} {hs : Function.Involutive (HopfAlgebra.antipode K (A := J))}



open BraidClosure.Grid

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
  [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
  (A : Grid ρ T hs X) (E : Matrix Y X K) (F : Matrix X Y K)
  (h : E * F = 1) (h' : F * E = 1)

/-- Transport the splitting by E and its inverse. These coordinate changes do not enter
the braid word. -/
def changeGrid : Grid ρ T hs Y where
  index := A.index
  shape := A.shape
  embed i := E * A.embed i
  read i := A.read i * F
  total := by
    calc
      _ = E * (∑ i, A.embed i * A.read i) * F := by
        simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc]
      _ = _ := by rw [A.total,Matrix.mul_one,h]
  valid i j := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc F,h',Matrix.one_mul]
    exact A.valid i j

theorem change_in : A.Map (changeGrid A E F h h') E := by
  intro i j
  simp only [changeGrid,Matrix.mul_assoc,← Matrix.mul_assoc F,h',Matrix.one_mul]
  exact A.valid i j

theorem change_out : (changeGrid A E F h h').Map A F := by
  intro i j
  simp only [changeGrid,Matrix.mul_assoc,← Matrix.mul_assoc F,h',Matrix.one_mul]
  exact A.valid i j

theorem cup_natural {E F : Matrix Y X K} (h : E * Fᵀ = 1) :
    (E ⊗ₖ F) * Rep.up K X = Rep.up K Y := by
  ext ⟨a,b⟩ u
  have hv := congrArg (fun M => M a b) h
  simpa [Rep.up,Rep.down,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,
    mul_ite] using hv

theorem cap_natural {E F : Matrix X Y K} (h : Eᵀ * F = 1) :
    Rep.down K X * (E ⊗ₖ F) = Rep.down K Y := by
  ext u ⟨a,b⟩
  have hv := congrArg (fun M => M a b) h
  simpa [Rep.down,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,
    ite_mul] using hv

variable [CharZero K] [∀ i, NeZero (d i)]
    {A} {A' : Grid ρ T hs X} {E F}

theorem change_dual (dual : A.Duality A') (h : E * F = 1) (h' : F * E = 1) :
    (changeGrid A E F h h').Duality
      (changeGrid A' Fᵀ Eᵀ (by rw [← Matrix.transpose_mul,h,Matrix.transpose_one])
        (by rw [← Matrix.transpose_mul,h',Matrix.transpose_one])) := by
  have ht : Fᵀ * Eᵀ = 1 := by rw [← Matrix.transpose_mul,h,Matrix.transpose_one]
  have hu : Eᵀ * Fᵀ = 1 := by rw [← Matrix.transpose_mul,h',Matrix.transpose_one]
  have ie := change_in A E F h h'
  have if' := change_in A' Fᵀ Eᵀ ht hu
  have oe := change_out A E F h h'
  have of' := change_out A' Fᵀ Eᵀ ht hu
  constructor
  · have hv := dual.up.trans (ie.prod if')
    rw [cup_natural (by rw [Matrix.transpose_transpose,h])] at hv
    exact hv
  · have hv := (oe.prod of').trans dual.down
    rw [cap_natural ht] at hv
    exact hv
  · have hv := dual.up'.trans (if'.prod ie)
    rw [cup_natural ht] at hv
    exact hv
  · have hv := (of'.prod oe).trans dual.down'
    rw [cap_natural (by rw [Matrix.transpose_transpose,h])] at hv
    exact hv

theorem change_cross {B : Grid ρ T hs Z}
    {P : J →ₐ[K] Matrix X X K} {Q : J →ₐ[K] Matrix Y Y K}
    {R : J →ₐ[K] Matrix Z Z K} (ha : A.Interchange B P R) (h : E * F = 1) (h' : F * E = 1)
    (he : Rep.Hom P Q E) :
    (changeGrid A E F h h').Interchange B Q R := by
  have ie := change_in A E F h h'
  have oe := change_out A E F h h'
  have left (C : Crossing K J) (hc : (A.tensor B).Map (B.tensor A) (Rep.crossing P R C)) :
      ((changeGrid A E F h h').tensor B).Map (B.tensor (changeGrid A E F h h'))
        (Rep.crossing Q R C) := by
    have hv := ((oe.tensorRight B).trans hc).trans (ie.tensorLeft B)
    rw [← Matrix.mul_assoc,← Rep.natural C _ _ _ _ he (Rep.identity R),
      Matrix.mul_assoc,← Matrix.mul_kronecker_mul,h,Matrix.one_mul,
      Matrix.one_kronecker_one,Matrix.mul_one] at hv
    exact hv
  have right (C : Crossing K J) (hc : (B.tensor A).Map (A.tensor B) (Rep.crossing R P C)) :
      (B.tensor (changeGrid A E F h h')).Map ((changeGrid A E F h h').tensor B)
        (Rep.crossing R Q C) := by
    have hv := ((oe.tensorLeft B).trans hc).trans (ie.tensorRight B)
    rw [← Matrix.mul_assoc,← Rep.natural C _ _ _ _ (Rep.identity R) he,
      Matrix.mul_assoc,← Matrix.mul_kronecker_mul,h,Matrix.one_mul,
      Matrix.one_kronecker_one,Matrix.mul_one] at hv
    exact hv
  exact ⟨left _ ha.over,left _ ha.under,right _ ha.over',right _ ha.under'⟩

end LeanK6.Ribbon
