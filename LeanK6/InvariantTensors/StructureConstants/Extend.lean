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

public import LeanK6.InvariantTensors.StructureConstants.Display
public import LeanK6.TensorNorms.ValuedFields.UltraPolynomial

/-! # Extension of scalars on the structural tuple -/
@[expose] public section
noncomputable section
namespace LeanK6.Structure
open LeanK6.Fusion LeanK6.Rigidity Matrix
open scoped Kronecker

variable {k E : Type} [Field k] [Field E] (φ : k →+* E)
    {S : Type} [Fintype S] [DecidableEq S] {D : Shape S} {F : Rules S}
    {V : S → Type} [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]

section
variable {A B C I : Type}

theorem send_one [DecidableEq A] : (1 : Matrix A A k).map φ = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)

theorem send_zero : (0 : Matrix A B k).map φ = 0 := by
  ext i j
  exact map_zero φ

theorem send_smul (z : k) (M : Matrix A B k) : (z • M).map φ = φ z • M.map φ := by
  ext i j
  exact map_mul φ z (M i j)

theorem send_sum (s : Finset I) (M : I → Matrix A B k) :
    (∑ i ∈ s, M i).map φ = ∑ i ∈ s, (M i).map φ := by
  ext i j
  simp only [Matrix.map_apply,Matrix.sum_apply,map_sum]

theorem send_second [Fintype C] (M : Matrix (A × C) (B × C) k) :
    (second M).map φ = second (M.map φ) := by
  ext i j
  exact map_sum φ _ _

theorem send_first [Fintype C] (M : Matrix (C × A) (C × B) k) :
    (first M).map φ = first (M.map φ) := by
  ext i j
  exact map_sum φ _ _

theorem send_submatrix {I J : Type} (M : Matrix A B k) (f : I → A) (g : J → B) :
    (M.submatrix f g).map φ = (M.map φ).submatrix f g := rfl

end

variable (T : Trivalent F V k)

def extendTrivalent : Trivalent F V E where
  card := T.card
  u a c d i := (T.u a c d i).map φ
  p a c d i := (T.p a c d i).map φ
  dual a c d i j := by
    rw [← Matrix.map_mul,T.dual]
    split
    · exact send_one _
    · exact send_zero _
  disjoint a c d e h i j := by
    rw [← Matrix.map_mul,T.disjoint _ _ _ _ h,send_zero]
  complete a c := by
    have h := congrArg (fun M => M.map φ) (T.complete a c)
    simpa only [send_sum,Matrix.map_mul,send_one] using h
  rscalar a c d i j := by
    obtain ⟨s,hs⟩ := T.rscalar a c d i j
    refine ⟨φ s,?_⟩
    rw [← Matrix.map_mul,← send_second,hs,send_smul,send_one]
  lscalar a c d i j := by
    obtain ⟨s,hs⟩ := T.lscalar a c d i j
    refine ⟨φ s,?_⟩
    rw [← Matrix.map_mul,← send_first,hs,send_smul,send_one]
  lzero a c c' d h i j := by
    rw [← Matrix.map_mul,← send_first,T.lzero _ _ _ _ h,send_zero]

def Tags.extend (A : Tags D V k) : Tags D V E where
  over a c := (A.over a c).map φ
  under a c := (A.under a c).map φ
  up m := (A.up m).map φ
  down m := (A.down m).map φ

variable {T} {A : Tags D V k} {x : D.Entry F → k}

theorem Display.extend (h : Display A T x) :
    Display (A.extend φ) (extendTrivalent φ T) (φ ∘ x) := by
  constructor
  · constructor
    · intro a b c d i
      have hm := congrArg (fun M => M.map φ) (h.assoc.left a b c d i)
      simp only [Trivalent.L,Trivalent.R,send_submatrix,Matrix.map_mul,Ultra.map_tensor,
        send_one,send_sum,send_smul] at hm
      exact hm
    · intro a b c d i j
      have hm := congrArg (fun M => M.map φ) (h.assoc.dual a b c d i j)
      simp only [Trivalent.Q,Trivalent.R,send_submatrix,Matrix.map_mul,Ultra.map_tensor,
        send_one,send_smul] at hm
      exact hm
  · intro a c d i j
    have hm := congrArg (fun M => M.map φ) (h.over a c d i j)
    simp only [Matrix.map_mul,send_smul,send_one] at hm
    exact hm
  · intro a c d i j
    have hm := congrArg (fun M => M.map φ) (h.under a c d i j)
    simp only [Matrix.map_mul,send_smul,send_one] at hm
    exact hm
  · intro m i
    have hm := congrArg (fun M => M.map φ) (h.up m i)
    simp only [Matrix.map_mul,send_smul,send_one] at hm
    exact hm
  · intro m i
    have hm := congrArg (fun M => M.map φ) (h.down m i)
    simp only [Matrix.map_mul,send_smul,send_one] at hm
    exact hm

end LeanK6.Structure
