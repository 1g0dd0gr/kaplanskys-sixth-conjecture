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

public import LeanK6.ColoredSpheres.RibbonOperators.Exchange

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-! # Idempotent imposing the two-sided braided compatibility -/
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

def gate (h : Function.Involutive S) : J ⊗[k] A :=
  ∑ i, wire ρ T (e i) * wire ρ (T.reverse h) (d i)

include hd hm hs hb in
theorem gate_right (x : A) :
    gate ρ T e d hs * wire ρ T x = gate ρ T e d hs * wire ρ (T.reverse hs) x := by
  let U := T.reverse hs
  let L := (LinearMap.mul' k (J ⊗[k] A)).comp (TensorProduct.map (wire ρ T) (wire ρ U))
  have ls (a b : A) : L (a ⊗ₜ[k] b) = wire ρ T a * wire ρ U b := rfl
  have ls' (h : J) (b : A) :
      (∑ i, wire ρ T (e i * b) * wire ρ U (ρ (S h) (d i))) =
      ∑ i, wire ρ T (ρ h (e i) * b) * wire ρ U (d i) := by
    have H := congrArg (L.comp ((LinearMap.mulRight k b).rTensor A))
      (dual_slide ρ hm hs e d hd h)
    simp only [map_sum,LinearMap.comp_apply,LinearMap.rTensor_tmul,LinearMap.mulRight_apply,ls] at H
    exact H.symm
  unfold gate
  change (∑ i, wire ρ T (e i) * wire ρ U (d i)) * wire ρ T x =
    (∑ i, wire ρ T (e i) * wire ρ U (d i)) * wire ρ U x
  simp only [Finset.sum_mul,mul_assoc,exchange ρ T U (opposite ρ T hb hs),Finset.mul_sum,
    ← wire_product ρ U hm]
  simp only [← mul_assoc,← wire_product ρ T hm]
  rw [Finset.sum_comm]
  simp only [show U.r = T.l from rfl,show U.l = fun i => S (T.r i) from rfl,ls']
  rw [Finset.sum_comm]
  have lt (a : A) : (∑ i : Fin U.n, wire ρ T (ρ (T.r i) a * ρ (T.l i) x)) = wire ρ T (x*a) := by
    have H := congrArg (wire ρ T) (hb x a)
    rw [map_sum] at H
    exact H.symm
  simp only [← Finset.sum_mul,lt]
  have hc := congrArg L (dual_central e d hd x)
  simpa only [map_sum,ls] using hc

include hd hm hs hb hu in
theorem gate_idempotent : gate ρ T e d hs * gate ρ T e d hs = gate ρ T e d hs := by
  classical
  let P := gate ρ T e d hs
  change P * (∑ i, wire ρ T (e i) * wire ρ (T.reverse hs) (d i)) = P
  rw [Finset.mul_sum]
  have hg (x : A) : P * wire ρ T x = P * wire ρ (T.reverse hs) x :=
    gate_right ρ T e d hd hm hs hb x
  simp only [← mul_assoc,hg]
  simp only [mul_assoc,← wire_product ρ (T.reverse hs) hm,← Finset.mul_sum,← map_sum,
    dual_product e d hd,wire_unit ρ (T.reverse hs) hu,mul_one]

end Channel
end LeanK6.ColoredSpheres.Braid

