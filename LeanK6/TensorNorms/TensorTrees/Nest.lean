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

public import LeanK6.TensorNorms.TensorTrees.Slide

/-! # Nested evaluations and the reversal of the two dual factors -/
@[expose] public section
noncomputable section
namespace LeanK6.Tree
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.Simple Matrix
open scoped Kronecker

variable (K A B : Type) [Field K] [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]

def innerCup : Matrix (A × A × B) B K :=
  perm K (Equiv.prodAssoc A A B) *
    ((Duality.cup K A ⊗ₖ (1 : Matrix B B K)) * perm K (Equiv.punitProd B).symm)

def nestedCup : Matrix ((B × A) × A × B) Unit K :=
  perm K (Equiv.prodAssoc B A (A × B)).symm *
    (((1 : Matrix B B K) ⊗ₖ innerCup K A B) * Duality.cup K B)

def innerCap : Matrix B (A × A × B) K :=
  perm K (Equiv.punitProd B) *
    ((Duality.cap K A ⊗ₖ (1 : Matrix B B K)) * perm K (Equiv.prodAssoc A A B).symm)

def nestedCap : Matrix Unit ((B × A) × A × B) K :=
  Duality.cap K B *
    (((1 : Matrix B B K) ⊗ₖ innerCap K A B) * perm K (Equiv.prodAssoc B A (A × B)))

theorem innerCup_entry (a c : A) (b d : B) :
    innerCup K A B (a,c,b) d =
      (1 : Matrix A A K) a c * (1 : Matrix B B K) b d := by
  rw [innerCup,perm_mul_entry,mul_perm_entry]
  rfl

theorem nestedCup_entry (a c : A) (b d : B) :
    nestedCup K A B ((b,a),c,d) () =
      (1 : Matrix A A K) a c * (1 : Matrix B B K) b d := by
  rw [nestedCup,perm_mul_entry,Matrix.mul_apply]
  simp [Fintype.sum_prod_type,innerCup_entry,Duality.cup,Duality.cap,Matrix.one_apply]
  split_ifs <;> simp_all

theorem innerCap_eq : innerCap K A B = (innerCup K A B)ᵀ := by
  unfold innerCap innerCup
  rw [Matrix.transpose_mul,Matrix.transpose_mul,transpose_perm,transpose_perm,
    Equiv.symm_symm,Matrix.mul_assoc,← kroneckerMap_transpose,Matrix.transpose_one]
  rfl

theorem nestedCap_eq : nestedCap K A B = (nestedCup K A B)ᵀ := by
  unfold nestedCap nestedCup
  rw [Matrix.transpose_mul,Matrix.transpose_mul,transpose_perm,Equiv.symm_symm,
    Matrix.mul_assoc,innerCap_eq,← kroneckerMap_transpose,Matrix.transpose_one]
  rfl

theorem slide_reverse :
    slide (nestedCup K A B) (Duality.cap K (A × B)) = perm K (Equiv.prodComm A B) := by
  ext ⟨b,a⟩ ⟨c,d⟩
  rw [slide_entry,Fintype.sum_eq_single (c,d)]
  · rw [nestedCup_entry]
    by_cases ha : a = c <;> by_cases hb : b = d <;>
      simp [Duality.cap,Matrix.one_apply,perm,Prod.ext_iff,ha,hb]
  · intro i hi
    simp [Duality.cap,Matrix.one_apply,hi]

theorem slide_reverse_inv :
    slide (Duality.cup K (A × B)) (nestedCap K B A) =
      perm K (Equiv.prodComm A B).symm := by
  ext ⟨a,b⟩ ⟨d,c⟩
  rw [slide_entry,nestedCap_eq,Fintype.sum_eq_single (a,b)]
  · rw [Matrix.transpose_apply,nestedCup_entry]
    by_cases ha : a = c <;> by_cases hb : b = d <;>
      simp [Duality.cup,Duality.cap,Matrix.one_apply,perm,Prod.ext_iff,ha,hb]
  · intro i hi
    simp [Duality.cup,Duality.cap,Matrix.one_apply,Ne.symm hi]

end LeanK6.Tree
