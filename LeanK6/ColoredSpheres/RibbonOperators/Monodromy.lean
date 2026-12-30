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

public import LeanK6.ColoredSpheres.RibbonOperators.Gate
public import LeanK6.ColoredSpheres.RibbonOperators.DirectionalValues

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-! # Monodromy description of the braided idempotent -/
noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
namespace LeanK6.ColoredSpheres.Braid
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

variable {k J : Type*} [Field k] [Ring J] [HopfAlgebra k J]

namespace Channel
open LeanK6.PeriodMaps.InvariantIntegral LeanK6.TraceBounds.Diagonal
variable {A : Type*} [Ring A] [Algebra k A] (ρ : J →ₐ[k] Module.End k A)
  (T : Crossing k J)
local notation "S" => antipode k (A:=J)

variable {ι : Type*} [Fintype ι] (e : Basis ι k A) (d : ι → A)
  (hd : ∀ i x, reg k A (d i*x) = e.repr x i)
  (hm : MultActionCompat ρ) (hs : Function.Involutive (antipode k (A:=J))) (hb : Braided ρ T) (hu : UnitAction ρ)

include hd hm hs in
theorem gate_frames :
    gate ρ T e d hs = ∑ i, frame ρ T (e i) (d i) := by
  simp only [gate,wire_apply,Finset.sum_mul]
  simp only [frame,Finset.mul_sum,Algebra.TensorProduct.tmul_mul_tmul]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  let f := (LinearMap.mul' k A).comp ((ρ (T.l i)).rTensor A)
  have h := congrArg f (dual_slide ρ hm hs e d hd (T.r j))
  simp only [f,map_sum,LinearMap.comp_apply,LinearMap.rTensor_tmul,
    LinearMap.mul'_apply] at h
  simp only [← TensorProduct.tmul_sum,map_mul,mul_apply_eq_comp]
  exact congrArg (fun z => (T.r i * T.l j) ⊗ₜ[k] z) h.symm

include hd hm hs hb in
theorem probe_gate (w : J ⊗[k] A) :
    probe ρ (gate ρ T e d hs * w) = probe ρ w := by
  classical
  rw [gate_frames ρ T e d hd hm hs]
  exact probe_sum ρ T hb e d (dual_product e d hd) w

end Channel
end LeanK6.ColoredSpheres.Braid

