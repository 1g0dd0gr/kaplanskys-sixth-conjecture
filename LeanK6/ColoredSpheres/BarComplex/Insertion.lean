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

public import LeanK6.ColoredSpheres.BarComplex.Relative

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-!
# The bar comparison is the insertion of central entries

The chain map on every term above the augmentation is identity on both
outer factors and is induced by R → B on all internal factors. It lifts
ordinary multiplication on the relative tensor product.
-/
noncomputable section
open Module TensorProduct
namespace LeanK6.ColoredSpheres.Bar
universe u v
variable {k : Type u} {R B : Type v} [Field k] [CommRing R] [Ring B]
  [Algebra k R] [Algebra k B] [Algebra R B] [IsScalarTower k R B]

variable (k R B) in
def insertRaw : ∀ n, (rel k R B n).V →ₗ[k] (term k B n).V
  | 0 => (LinearMap.mul' R B).restrictScalars k
  | n+1 => (ins k R B n).lTensor B

theorem insert_zero (a b : B) : insertRaw k R B 0 (a ⊗ₜ[R] b) = a*b :=
  LinearMap.mul'_apply

theorem insert_tmul (n : ℕ) (a : B) (x : (tail k R B n).V) :
    insertRaw k R B (n+1) (a ⊗ₜ[k] x) = a ⊗ₜ[k] ins k R B n x :=
  LinearMap.lTensor_tmul _ _ _ _

theorem insert_left (n : ℕ) (a : B) (x : (rel k R B n).V) :
    insertRaw k R B n ((rel k R B n).L a x) = (term k B n).L a (insertRaw k R B n x) := by
  cases n with
  | zero =>
    change B ⊗[R] B at x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul b c =>
      change insertRaw k R B 0 ((LinearMap.mulLeft R a).rTensor B (b ⊗ₜ[R] c)) =
        a * insertRaw k R B 0 (b ⊗ₜ[R] c)
      rw [LinearMap.rTensor_tmul,insert_zero,insert_zero]
      exact mul_assoc _ _ _
  | succ n =>
    change B ⊗[k] (tail k R B n).V at x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul b z => rw [rel_left,insert_tmul,insert_tmul,term_left]

theorem insert_right (n : ℕ) (a : Bᵐᵒᵖ) (x : (rel k R B n).V) :
    insertRaw k R B n ((rel k R B n).R a x) = (term k B n).R a (insertRaw k R B n x) := by
  cases n with
  | zero =>
    change B ⊗[R] B at x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul b c =>
      change insertRaw k R B 0 ((LinearMap.mulRight R a.unop).lTensor B (b ⊗ₜ[R] c)) =
        insertRaw k R B 0 (b ⊗ₜ[R] c) * a.unop
      rw [LinearMap.lTensor_tmul,insert_zero,insert_zero]
      exact (mul_assoc _ _ _).symm
  | succ n =>
    change B ⊗[k] (tail k R B n).V at x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul b z => rw [rel_right,insert_tmul,insert_tmul,term_right,ins_right]

variable (k R B) in
def insertion (n : ℕ) : RelWord k R B n →ₗ[B ⊗[k] Bᵐᵒᵖ] Word k B n where
  toFun := insertRaw k R B n
  map_add' := map_add (insertRaw k R B n)
  map_smul' t x := by
    change insertRaw k R B n (t • x) = t • (insertRaw k R B n x : Word k B n)
    induction t using TensorProduct.induction_on with
    | zero =>
      exact (congrArg (insertRaw k R B n) (zero_smul (B ⊗[k] Bᵐᵒᵖ) x)).trans
        ((map_zero _).trans (zero_smul (B ⊗[k] Bᵐᵒᵖ) (insertRaw k R B n x : Word k B n)).symm)
    | add a b ha hb => rw [add_smul,add_smul,map_add,ha,hb]
    | tmul a b =>
      exact (congrArg (insertRaw k R B n) ((rel k R B n).act a b x)).trans
        ((insert_left n a _).trans ((congrArg ((term k B n).L a) (insert_right n b _)).trans
          ((term k B n).act a b _).symm))

variable (k R B) in
theorem insertion_chain (n : ℕ) :
    (differential k B n).comp (insertion k R B (n+1)) =
    (insertion k R B n).comp (relD k R B n) := by
  apply LinearMap.ext
  intro x
  change raw k B n (insertRaw k R B (n+1) x) = insertRaw k R B n (relRaw k R B n x)
  change B ⊗[k] (tail k R B n).V at x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul a x =>
    rw [insert_tmul]
    cases n with
    | zero =>
      rw [raw_zero,relRaw_zero,insert_zero]
      rfl
    | succ n =>
      change R ⊗[k] (tail k R B n).V at x
      induction x using TensorProduct.inductionOn with
      | add x y hx hy => simp only [map_add,TensorProduct.tmul_add,hx,hy]
      | tmul r z =>
        rw [raw_succ,relRaw_succ,map_sub,insert_tmul,insert_tmul,ins_comm,
          ins_tmul,term_left,← Algebra.commutes,← Algebra.smul_def]

variable (k) in
theorem insertion_split (s : SplitMul R B) :
    ∃ g : Word k B 0 →ₗ[B ⊗[k] Bᵐᵒᵖ] RelWord k R B 0,
      (insertion k R B 0).comp g = LinearMap.id := by
  let p : RelWord k R B 0 ≃+ B ⊗[R] B := AddEquiv.refl _
  let q : Word k B 0 ≃+ B := AddEquiv.refl _
  refine sectionOfSplit s p q (insertion k R B 0) ?_ ?_ ?_
  · intro a b z
    exact (rel k R B 0).act a (MulOpposite.op b) z
  · intro a b z
    exact (term k B 0).act a (MulOpposite.op b) z
  · intro z
    rfl

end LeanK6.ColoredSpheres.Bar

