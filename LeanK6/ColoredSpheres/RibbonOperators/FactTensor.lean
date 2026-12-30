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

public import LeanK6.ColoredSpheres.RibbonOperators.Product
public import LeanK6.ColoredSpheres.RibbonOperators.Fact

@[expose] public section

/-! # Tensor products preserve factorizability -/
noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
namespace LeanK6.ColoredSpheres.Braid
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

variable {k J : Type*} [Field k] [Ring J] [HopfAlgebra k J]

namespace Crossing
variable (T U : Crossing k J)
local notation "D" => J ⊗[k] J

theorem product_drinfeld (x y : Module.Dual k J) :
    (T.product U).drinfeld (TensorProduct.lift (x.smulRight y)) =
    T.drinfeld x ⊗ₜ[k] U.drinfeld y := by
  let F := fun (a b c d : D) => (TensorProduct.lift (x.smulRight y)) (b*c) • (a*d)
  rw [drinfeld_apply,T.product_sum U
    (fun a b => ∑ i, F a b ((T.product U).l i) ((T.product U).r i))]
  simp only [T.product_sum U (F _ _)]
  simp only [drinfeld_apply,TensorProduct.sum_tmul]
  simp only [TensorProduct.tmul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  simp only [F,Algebra.TensorProduct.tmul_mul_tmul,TensorProduct.lift.tmul,
    LinearMap.smulRight_apply,LinearMap.smul_apply,smul_eq_mul, TensorProduct.tmul_smul,
    TensorProduct.smul_tmul',smul_smul]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun p _ =>
    Finset.sum_congr rfl fun q _ => by rw [mul_comm (x _) (y _)]

theorem product_factorizable (hT : Function.Surjective T.drinfeld)
    (hU : Function.Surjective U.drinfeld) : Function.Surjective (T.product U).drinfeld := by
  apply LinearMap.range_eq_top.mp
  apply eq_top_iff.mpr
  intro z hz
  clear hz
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => exact Submodule.add_mem _ hx hy
  | tmul x y =>
    obtain ⟨u,rfl⟩ := hT x
    obtain ⟨v,rfl⟩ := hU y
    exact ⟨_,T.product_drinfeld U u v⟩

end Crossing
end LeanK6.ColoredSpheres.Braid

