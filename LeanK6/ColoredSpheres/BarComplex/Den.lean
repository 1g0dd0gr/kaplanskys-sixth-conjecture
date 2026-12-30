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

public import LeanK6.ColoredSpheres.BarComplex.Frame

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-!
# The central denominator on the ordinary and relative bar terms
-/
noncomputable section
open Module LinearMap TensorProduct
namespace LeanK6.ColoredSpheres.Bar

attribute [local instance low] coeffCommutes tensModule

universe v
variable (k : Type*) {R : Type v} (B : Type v) [Field k] [CommRing R] [Ring B]
  [Algebra k B] [Algebra R B]
  (X : Type*) [AddCommGroup X] [Module (B ⊗[k] Bᵐᵒᵖ) X]

def den (r : R) : X →ₗ[B ⊗[k] Bᵐᵒᵖ] X where
  toFun x := (algebraMap R B r ⊗ₜ[k] (1:Bᵐᵒᵖ)) • x
  map_add' _ _ := smul_add _ _ _
  map_smul' t x := by
    simp only [RingHom.id_apply,← mul_smul]
    congr 1
    induction t using TensorProduct.inductionOn with
    | add a b ha hb => rw [mul_add,add_mul,ha,hb]
    | tmul a b =>
      rw [Algebra.TensorProduct.tmul_mul_tmul,Algebra.TensorProduct.tmul_mul_tmul,
        one_mul,mul_one,Algebra.commutes]

theorem den_mul (r s : R) (x : X) :
    den k B X (r*s) x = den k B X r (den k B X s x) := by
  change (algebraMap R B (r*s) ⊗ₜ[k] (1:Bᵐᵒᵖ)) • x =
    (algebraMap R B r ⊗ₜ[k] (1:Bᵐᵒᵖ)) • (algebraMap R B s ⊗ₜ[k] (1:Bᵐᵒᵖ)) • x
  rw [← mul_smul,Algebra.TensorProduct.tmul_mul_tmul,map_mul,one_mul]

variable {X} {Y : Type*} [AddCommGroup Y] [Module (B ⊗[k] Bᵐᵒᵖ) Y]
theorem den_comm (r : R) (f : X →ₗ[B ⊗[k] Bᵐᵒᵖ] Y) (x : X) :
    f (den k B X r x) = den k B Y r (f x) :=
  map_smul f (algebraMap R B r ⊗ₜ[k] (1:Bᵐᵒᵖ)) x

variable [Algebra k R] [IsScalarTower k R B]
theorem tens_den [Module k X] [IsScalarTower k (B ⊗[k] Bᵐᵒᵖ) X]
    (r : R) (z : Tens k (B ⊗[k] Bᵐᵒᵖ) B X) :
    tens k B (den k B X r) z = r • z := by
  induction z using Submodule.Quotient.induction_on with
  | H z =>
    let q := (bal k (B ⊗[k] Bᵐᵒᵖ) B X).mkQ
    change tens k B (den k B X r) (q z) = r • q z
    induction z using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add,map_add,ha,hb,smul_add]
    | tmul u x =>
      unfold q
      rw [tens_pure]
      change pair _ k u ((algebraMap R B r ⊗ₜ[k] MulOpposite.op (1:B)) • x) =
        r • pair (B ⊗[k] Bᵐᵒᵖ) k u x
      rw [← pair_balance,coeff_act,one_mul,← Algebra.commutes,← Algebra.smul_def,pair_smul]

theorem den_rel (n : ℕ) (r : R) (x : (rel k R B (n+1)).V) :
    den k B (RelWord k R B (n+1)) r x = (r • (x : B ⊗[k] (tail k R B n).V) : B ⊗[k] (tail k R B n).V) := by
  refine ((rel k R B (n+1)).act (algebraMap R B r) (1:Bᵐᵒᵖ) x).trans ?_
  rw [map_one,one_apply_eq_self]
  change B ⊗[k] (tail k R B n).V at x
  induction x using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add,ha,hb,smul_add]
  | tmul a b => rw [rel_left,← Algebra.smul_def,smul_tmul']

omit [Algebra k R] [IsScalarTower k R B] in
theorem den_word (r : R) (x : B) :
    den k B (Word k B 0) r x = (r • x : B) := by
  have h := (regular k B).act (algebraMap R B r) (MulOpposite.op (1:B)) x
  refine h.trans ?_
  let x' : B := x
  change algebraMap R B r * (x' * 1) = r • x'
  rw [mul_one,Algebra.smul_def]

end LeanK6.ColoredSpheres.Bar

