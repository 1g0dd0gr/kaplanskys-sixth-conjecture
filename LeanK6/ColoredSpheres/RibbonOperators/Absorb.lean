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

public import LeanK6.ColoredSpheres.RibbonOperators.Det
public import LeanK6.ColoredSpheres.RibbonOperators.Shear
public import LeanK6.ColoredSpheres.RibbonOperators.Pivot

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Regular absorption forces a determinant root of unity for every representation -/
noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
namespace LeanK6.ColoredSpheres.Braid
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

variable {k J : Type*} [Field k] [Ring J] [HopfAlgebra k J]

namespace TwistOrders
open LeanK6.PeriodMaps.InvariantIntegral
variable {X Y Z : Type*} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  [AddCommGroup Z] [Module k Z] (a : J →ₐ[k] Module.End k X)
  (b : J →ₐ[k] Module.End k Y) (c : J →ₐ[k] Module.End k Z)


open LeanK6.TraceBounds.Diagonal
variable (T : Crossing k J)
variable [Module.Finite k J] [Module.Finite k X] [Module.Finite k Y]

def absorb (a : J →ₐ[k] Module.End k X) : (J ⊗[k] Y) ⊗[k] X ≃ₗ[k] (J ⊗[k] X) ⊗[k] Y :=
  (((TensorProduct.assoc k J Y X).trans ((TensorProduct.comm k Y X).lTensor J)).trans
    (TensorProduct.assoc k J X Y).symm).trans ((shear a).rTensor Y)

omit [Module.Finite k Y] in
theorem absorb_apply (g : J) (y : Y) (x : X) :
    absorb a ((g ⊗ₜ[k] y) ⊗ₜ[k] x) = shear a (g ⊗ₜ[k] x) ⊗ₜ[k] y := rfl

omit [Module.Finite k Y] in
theorem absorb_mon (z : (J ⊗[k] Y) ⊗[k] X) :
    absorb a ((mon T (reg k J) b).rTensor X z) =
      mon T (pair (reg k J) a) b (absorb a z) := by
  induction z using TensorProduct.inductionOn with
  | add u v hu hv => simp only [map_add,hu,hv]
  | tmul w x =>
    induction w using TensorProduct.inductionOn with
    | add u v hu hv => simp only [TensorProduct.add_tmul,map_add,hu,hv]
    | tmul g y =>
      rw [LinearMap.rTensor_tmul,absorb_apply]
      change absorb a (T.fullTurn (reg k J) b (g ⊗ₜ[k] y) ⊗ₜ[k] x) =
        T.fullTurn (pair (reg k J) a) b _
      rw [T.fullTurn_eq,T.fullTurn_eq,T.monodromy_sum]
      simp only [map_sum,LinearMap.sum_apply,pairAction_tmul,TensorProduct.sum_tmul,
        absorb_apply,← shear_equiv,LinearMap.rTensor_tmul]

theorem det_absorb :
    LinearMap.det (mon T (pair (reg k J) a) b) =
      LinearMap.det (mon T (reg k J) b) ^ finrank k X := by
  rw [← det_right (Y:=X)]
  exact (det_slide _ _ (absorb a) (absorb_mon a b T)).symm

theorem det_mon_torsion :
    LinearMap.det (mon T (reg k J) b) ^ finrank k J = 1 := by
  have h := det_absorb (reg k J) b T
  rw [det_mon] at h
  have hn : LinearMap.det (mon T (reg k J) b) ≠ 0 := by
    simpa only [mon,LinearEquiv.coe_det] using (LinearEquiv.det (T.fullTurn (reg k J) b)).ne_zero
  exact mul_left_cancel₀ (pow_ne_zero (finrank k J) hn) (h.trans (mul_one _).symm)

theorem det_reg (g : J) :
    LinearMap.det (pair (reg k J) a g) = LinearMap.det (reg k J g) ^ finrank k X := by
  rw [← det_right (Y:=X)]
  exact (det_slide _ _ (shear a) (shear_equiv a g)).symm

theorem det_curl (hs : Function.Involutive (antipode k (A:=J))) :
    LinearMap.det (a T.curl) ^ (finrank k J * finrank k J) = 1 := by
  have h : pair (reg k J) a T.curl * mon T (reg k J) a =
      TensorProduct.map (reg k J T.curl) (a T.curl) :=
    LinearMap.ext (T.block_balance (reg k J) a hs)
  have he := congrArg LinearMap.det h
  rw [map_mul,det_reg,det_pair] at he
  have hn : LinearMap.det (reg k J T.curl) ≠ 0 := by
    have e := congrArg (fun t => LinearMap.det (reg k J t)) (T.curl_twist hs)
    simp only [map_mul,map_one] at e
    exact left_ne_zero_of_mul_eq_one e
  have hr := mul_left_cancel₀ (pow_ne_zero _ hn) he
  rw [pow_mul,←hr,det_mon_torsion]

end TwistOrders

end LeanK6.ColoredSpheres.Braid

