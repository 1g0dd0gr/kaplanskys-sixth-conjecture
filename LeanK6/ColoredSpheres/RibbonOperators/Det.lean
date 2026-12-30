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

public import LeanK6.ColoredSpheres.RibbonOperators.Hexagon
public import Mathlib.LinearAlgebra.TensorProduct.Matrix
public import Mathlib.LinearAlgebra.Determinant

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Determinant factorization for the monodromy of tensor products
-/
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


theorem det_pair [Module.Finite k X] [Module.Finite k Y] (u : Module.End k X) (v : Module.End k Y) :
    LinearMap.det (TensorProduct.map u v) =
      LinearMap.det u ^ finrank k Y * LinearMap.det v ^ finrank k X := by
  let d := Module.finBasis k X
  let e := Module.finBasis k Y
  rw [← LinearMap.det_toMatrix (d.tensorProduct e),TensorProduct.toMatrix_map,Matrix.det_kronecker,
    LinearMap.det_toMatrix,LinearMap.det_toMatrix,Fintype.card_fin,Fintype.card_fin]

theorem det_right [Module.Finite k X] [Module.Finite k Y] (u : Module.End k X) :
    LinearMap.det (u.rTensor Y) = LinearMap.det u ^ finrank k Y := by
  change LinearMap.det (TensorProduct.map u (1 : Module.End k Y)) = _
  rw [det_pair,map_one,one_pow,mul_one]

theorem det_left [Module.Finite k X] [Module.Finite k Y] (v : Module.End k Y) :
    LinearMap.det (v.lTensor X) = LinearMap.det v ^ finrank k X := by
  change LinearMap.det (TensorProduct.map (1 : Module.End k X) v) = _
  rw [det_pair,map_one,one_pow,one_mul]

theorem det_slide (f : Module.End k X) (g : Module.End k Y) (e : X ≃ₗ[k] Y)
    (he : ∀ x, e (f x) = g (e x)) : LinearMap.det f = LinearMap.det g := by
  have h : e.toLinearMap ∘ₗ f ∘ₗ e.symm.toLinearMap = g := by
    ext y
    simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,he,e.apply_symm_apply]
  rw [← h,LinearMap.det_conj]

theorem det_factor (f : Module.End k X) (g : Module.End k Y) (h : Module.End k Z)
    (e : Y ≃ₗ[k] X) (s : X ≃ₗ[k] Z)
    (he : ∀ x, f x = e (g (e.symm (s.symm (h (s x)))))) :
    LinearMap.det f = LinearMap.det g * LinearMap.det h := by
  have t : f = (e.toLinearMap ∘ₗ g ∘ₗ e.symm.toLinearMap) ∘ₗ
      (s.symm.toLinearMap ∘ₗ h ∘ₗ s.symm.symm.toLinearMap) := LinearMap.ext he
  rw [t,LinearMap.det_comp,LinearMap.det_conj,LinearMap.det_conj]

variable (T : Crossing k J)

def mon (a : J →ₐ[k] Module.End k X) (b : J →ₐ[k] Module.End k Y) : Module.End k (X ⊗[k] Y) :=
  (T.fullTurn a b).toLinearMap

theorem mon_apply (z : X ⊗[k] Y) : mon T a b z = T.block b a (T.block a b z) := rfl

theorem det_mon [Module.Finite k X] [Module.Finite k Y] [Module.Finite k Z] :
    LinearMap.det (mon T (pair a b) c) =
      LinearMap.det (mon T b c) ^ finrank k X * LinearMap.det (mon T a c) ^ finrank k Y := by
  haveI : Module.Finite k (Y ⊗[k] Z) := Module.Finite.of_basis ((finBasis k Y).tensorProduct (finBasis k Z))
  haveI : Module.Finite k (X ⊗[k] Z) := Module.Finite.of_basis ((finBasis k X).tensorProduct (finBasis k Z))
  let e := (TensorProduct.assoc k X Y Z).symm
  let s := ((TensorProduct.assoc k X Y Z).trans ((T.block b c).lTensor X)).trans
      (TensorProduct.assoc k X Z Y).symm
  rw [← det_left (X:=X) (mon T b c),← det_right (Y:=Y) (mon T a c)]
  apply det_factor _ _ _ e s
  intro u
  rw [mon_apply,T.block_left,T.block_right]
  simp only [e,s,LinearEquiv.trans_apply,LinearEquiv.symm_trans_apply,
    LinearEquiv.symm_symm,LinearEquiv.symm_apply_apply,LinearEquiv.apply_symm_apply]
  have h1 (v : X ⊗[k] (Z ⊗[k] Y)) :
      (mon T b c).lTensor X (((T.block b c).lTensor X).symm v) =
        (T.block c b).toLinearMap.lTensor X v := by
    change ((T.block b c).trans (T.block c b)).lTensor X (((T.block b c).lTensor X).symm v) = _
    rw [LinearEquiv.lTensor_trans_apply,LinearEquiv.apply_symm_apply]
    rfl
  rw [h1]
  have h2 (v : (X ⊗[k] Z) ⊗[k] Y) :
      (mon T a c).rTensor Y v =
        (T.block c a).toLinearMap.rTensor Y ((T.block a c).toLinearMap.rTensor Y v) :=
    LinearEquiv.rTensor_trans_apply Y (T.block c a) (T.block a c) v
  rw [h2]
  rfl

end TwistOrders
end LeanK6.ColoredSpheres.Braid
