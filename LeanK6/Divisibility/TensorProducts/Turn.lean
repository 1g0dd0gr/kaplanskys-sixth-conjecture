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

public import LeanK6.TensorNorms.Filtrations.Form
public import LeanK6.TensorNorms.Filtrations.Natural

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
open scoped Kronecker
namespace LeanK6.Power.Half.Double

def turn (U V W Z : Type) : ((U × V) × (W × Z)) ≃ ((U × W) × (Z × V)) where
  toFun x := ((x.1.1,x.2.1),(x.2.2,x.1.2))
  invFun y := ((y.1.1,y.2.2),(y.1.2,y.2.1))
  left_inv x := by cases x; rfl
  right_inv y := by cases y; rfl

def unitPair : Unit × Unit ≃ Unit where
  toFun _ := ()
  invFun _ := ((),())
  left_inv := by rintro ⟨⟨⟩,⟨⟩⟩; rfl
  right_inv := by rintro ⟨⟩; rfl

variable (K : Type) [Field K]

theorem perm_mul_entry {A B C : Type} [Fintype A] [DecidableEq B]
    (e : A ≃ B) (M : Matrix A C K) (b : B) (c : C) : (perm K e * M) b c = M (e.symm b) c := by
  classical
  simp only [perm,Matrix.mul_apply,Matrix.of_apply,ite_mul,one_mul,zero_mul]
  have h (a : A) : b = e a ↔ a = e.symm b := by
    rw [eq_comm (a := b), Equiv.eq_symm_apply]
  simp [h]

theorem mul_perm_entry {A B C : Type} [Fintype B] [DecidableEq B]
    (e : A ≃ B) (M : Matrix C B K) (c : C) (a : A) : (M * perm K e) c a = M c (e a) := by
  simp [perm,Matrix.mul_apply,mul_ite]

@[simp] theorem transpose_perm {A B : Type} [DecidableEq A] [DecidableEq B] (e : A ≃ B) :
    Matrix.transpose (perm K e) = perm K e.symm := by
  ext a b
  have h : b = e a ↔ a = e.symm b := by
    rw [eq_comm (a := b), Equiv.eq_symm_apply]
  simp [perm,h]

variable {U V W Z U' V' W' Z' : Type}
    [Fintype U] [Fintype V] [Fintype W] [Fintype Z]
    [Fintype U'] [Fintype V'] [Fintype W'] [Fintype Z']
    [DecidableEq U] [DecidableEq V] [DecidableEq W] [DecidableEq Z]
    [DecidableEq U'] [DecidableEq V'] [DecidableEq W'] [DecidableEq Z']

theorem turnMul (A : Matrix U' U K) (B : Matrix V' V K)
    (C : Matrix W' W K) (D : Matrix Z' Z K) :
    perm K (turn U' V' W' Z') * ((A ⊗ₖ B) ⊗ₖ (C ⊗ₖ D)) * perm K (turn U V W Z).symm =
      (A ⊗ₖ C) ⊗ₖ (D ⊗ₖ B) := by
  ext a b
  rw [mul_perm_entry,perm_mul_entry]
  change (A a.1.1 b.1.1 * B a.2.2 b.2.2) * (C a.1.2 b.1.2 * D a.2.1 b.2.1) =
         (A a.1.1 b.1.1 * C a.1.2 b.1.2) * (D a.2.1 b.2.1 * B a.2.2 b.2.2)
  ring

theorem turnCap :
    perm K unitPair.symm * Duality.cap K (U × V) * perm K (turn U V U V).symm =
      Duality.cap K U ⊗ₖ Duality.cap K V := by
  ext a b
  rw [mul_perm_entry,perm_mul_entry]
  change (1 : Matrix (U × V) (U × V) K) (b.1.1,b.2.2) (b.1.2,b.2.1) =
    (1 : Matrix U U K) b.1.1 b.1.2 * (1 : Matrix V V K) b.2.1 b.2.2
  simp only [Matrix.one_apply]
  by_cases hu : b.1.1 = b.1.2 <;> by_cases hv : b.2.1 = b.2.2 <;>
    simp [Prod.ext_iff,hu,hv,eq_comm (a := b.2.2)]

theorem turnCup :
    perm K (turn U V U V) * Duality.cup K (U × V) * perm K unitPair =
      Duality.cup K U ⊗ₖ Duality.cup K V := by
  have h := congrArg Matrix.transpose (turnCap (U := U) (V := V) K)
  simpa only [Matrix.transpose_mul,transpose_perm,Equiv.symm_symm,Duality.cup,
    Matrix.mul_assoc] using! h




end LeanK6.Power.Half.Double
