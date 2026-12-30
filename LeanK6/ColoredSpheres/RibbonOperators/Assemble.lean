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

public import LeanK6.ColoredSpheres.RibbonOperators.FuseBraid

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Coherent assembling of doubled words into ordinary endomorphism spaces -/
noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
namespace LeanK6.ColoredSpheres.Braid
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

namespace RibbonOperators
open LeanK6.GroundField LeanK6.PeriodMaps.InvariantIntegral LeanK6.TraceBounds.Diagonal
universe u v w
variable {k : Type u} {J : Type v} [Field k] [Ring J] [HopfAlgebra k J]
local notation "S" => antipode k (A:=J)
local notation "D" => J ⊗[k] J
variable {X Y Z : Type*} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  [AddCommGroup Z] [Module k Z] (a : J →ₐ[k] Module.End k X)
  (b : J →ₐ[k] Module.End k Y) (c : J →ₐ[k] Module.End k Z) (T : Crossing k J)

def unitEnd (k : Type u) [Field k] : k ≃ₗ[k] Module.End k k where
  toFun := Algebra.lmul k k
  invFun H := H 1
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv := mul_one
  right_inv H := by
    apply LinearMap.ext
    intro x
    change H 1 * x = H x
    rw [mul_comm,← smul_eq_mul,← map_smul,smul_eq_mul,mul_one]

theorem unitEnd_equiv :
    Equivariant (trivial (J:=D) (k:=k)) (endAction (trivial (J:=J))) (unitEnd k).toLinearMap := by
  intro g z
  induction g using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,LinearMap.add_apply,map_add,hx,hy,map_add,LinearMap.add_apply]
  | tmul x y =>
    apply LinearMap.ext
    intro w
    rw [endAction_eval,trivial_apply,trivial_apply,trivial_apply,TensorProduct.counit_tmul,
      counit_antipode,smul_eq_mul]
    change counit (R:=k) y * counit (R:=k) x * z * w =
      counit (R:=k) x * (z * (counit (R:=k) y * w))
    ac_rfl

variable {n : ℕ} {d : Fin n → ℕ} (e : J ≃ₐ[k] SplitAlg k d)

def assemble : ∀ (p : List (Fin n)), (doubleWord e p).X ≃ₗ[k] Module.End k (word e p).X
  | [] => unitEnd k
  | i::p => ((assemble p).lTensor _).trans (fuse (simple e i) (word e p).act T)

theorem assemble_cons (i : Fin n) (p : List (Fin n))
    (u : (diagonal e i).X ⊗[k] (doubleWord e p).X) :
    assemble T e (i::p) u = fuse (simple e i) (word e p).act T
      (((assemble T e p).lTensor _) u) := by
  rw [assemble,LinearEquiv.trans_apply]
  rfl

theorem assemble_equiv (p : List (Fin n)) :
    Equivariant (doubleWord e p).act (endAction (word e p).act) (assemble T e p).toLinearMap := by
  induction p with
  | nil => rw [assemble]; exact unitEnd_equiv
  | cons i p ih =>
    intro g z
    let A := endAction (simple e i)
    let B := (doubleWord e p).act
    let C := endAction (word e p).act
    let L := (assemble T e p).toLinearMap.lTensor (Module.End k (Fin (d i) → k))
    let F := fuse (simple e i) (word e p).act T
    change assemble T e (i::p) (pair A B g z) = endAction (pair (simple e i) (word e p).act) g (assemble T e (i::p) z)
    rw [assemble_cons,assemble_cons]
    exact (congrArg F (lift_right B C A _ ih g z)).trans (fuse_equiv _ _ T g (L z))

end RibbonOperators
end LeanK6.ColoredSpheres.Braid
