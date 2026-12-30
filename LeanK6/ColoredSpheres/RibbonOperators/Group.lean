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

public import LeanK6.ColoredSpheres.RibbonOperators.PairPad

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Regrouping words into triples and quadruples -/
noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
namespace LeanK6.ColoredSpheres.Braid
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

namespace RibbonOperators
open LeanK6.GroundField LeanK6.PeriodMaps.InvariantIntegral
universe u v w
variable {k : Type u} {J : Type v} [Field k] [Ring J] [HopfAlgebra k J]

local notation "S" => antipode k (A:=J)
variable {I : Type w} (C : I → Label k J) {n : ℕ} {d : Fin n → ℕ} (e : J ≃ₐ[k] SplitAlg k d)
  (T : Crossing k J)

local notation "U" => fun p => Label.X (wordOf C p)
local notation "A" => fun p => Label.act (wordOf C p)

open DiskBraids

variable (p q r s : List I)

def group3 : U p ⊗[k] (U q ⊗[k] U r) ≃ₗ[k] U (p++(q++r)) :=
  ((joinOf C q r).lTensor _).trans (joinOf C p (q++r))

theorem group3_apply (x : U p) (y : U q) (z : U r) :
    group3 C p q r (x ⊗ₜ[k] (y ⊗ₜ[k] z)) =
      joinOf C p (q++r) (x ⊗ₜ[k] joinOf C q r (y ⊗ₜ[k] z)) := by
  rw [group3,LinearEquiv.trans_apply,LinearEquiv.lTensor_tmul]

theorem group3_assoc (w : U p ⊗[k] U q) (z : U r) :
    group3 C p q r (TensorProduct.assoc k _ _ _ (w ⊗ₜ[k] z)) =
      changeOf C (List.append_assoc p q r) (joinOf C (p++q) r (joinOf C p q w ⊗ₜ[k] z)) := by
  induction w using TensorProduct.inductionOn with

  | add x y hx hy => simp only [TensorProduct.add_tmul,map_add,hx,hy]
  | tmul x y => rw [TensorProduct.assoc_tmul,group3_apply,join_assoc]

theorem group3_equiv :
    Equivariant (pair (A p) (pair (A q) (A r))) (A (p++(q++r)))
      (group3 C p q r).toLinearMap := by
  intro g z
  exact (congrArg (joinOf C p (q++r)) (lift_right _ _ (A p) _ (join_equiv C q r) g z)).trans
    (join_equiv C p (q++r) g _)

def group4 : U p ⊗[k] (U q ⊗[k] (U r ⊗[k] U s)) ≃ₗ[k] U (p++(q++(r++s))) :=
  ((group3 C q r s).lTensor _).trans (joinOf C p _)

theorem group4_apply (x : U p) (y : U q) (z : U r) (t : U s) :
    group4 C p q r s (x ⊗ₜ[k] (y ⊗ₜ[k] (z ⊗ₜ[k] t))) =
      joinOf C p _ (x ⊗ₜ[k] joinOf C q _ (y ⊗ₜ[k] joinOf C r s (z ⊗ₜ[k] t))) := by
  rw [group4,LinearEquiv.trans_apply,LinearEquiv.lTensor_tmul,group3_apply]

theorem group4_eq (x : U p) (w : U q ⊗[k] (U r ⊗[k] U s)) :
    group4 C p q r s (x ⊗ₜ[k] w) = joinOf C p _ (x ⊗ₜ[k] group3 C q r s w) := by
  rw [group4,LinearEquiv.trans_apply,LinearEquiv.lTensor_tmul]

theorem group4_pre (x : U p) (y : U q) (z : U r ⊗[k] U s) :
    group4 C p q r s (x ⊗ₜ[k] (y ⊗ₜ[k] z)) =
      group3 C p q (r++s) (x ⊗ₜ[k] (y ⊗ₜ[k] joinOf C r s z)) := by
  rw [group4_eq,group3_apply,group3,LinearEquiv.trans_apply,LinearEquiv.lTensor_tmul]

theorem group4_assoc (w : U p ⊗[k] U q) (z : U r ⊗[k] U s) :
    group4 C p q r s (TensorProduct.assoc k _ _ _ (w ⊗ₜ[k] z)) =
      group3 C p q (r++s) (TensorProduct.assoc k _ _ _ (w ⊗ₜ[k] joinOf C r s z)) := by
  induction w using TensorProduct.inductionOn with

  | add x y hx hy => simp only [TensorProduct.add_tmul,map_add,hx,hy]
  | tmul x y => rw [TensorProduct.assoc_tmul,TensorProduct.assoc_tmul,group4_pre]

theorem group4_equiv :
    Equivariant (pair (A p) (pair (A q) (pair (A r) (A s)))) (A (p++(q++(r++s))))
      (group4 C p q r s).toLinearMap := by
  intro g z
  exact (congrArg (joinOf C p (q++(r++s))) (lift_right _ _ (A p) _ (group3_equiv C q r s) g z)).trans
    (join_equiv C p _ g _)

end RibbonOperators
end LeanK6.ColoredSpheres.Braid
