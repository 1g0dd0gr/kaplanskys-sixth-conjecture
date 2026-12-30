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

public import LeanK6.ColoredSpheres.RibbonOperators.Cross
public import LeanK6.Algebra.Double.DoubleCoalgebra

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5400

/-!
# The R-matrix of the presented double
-/
noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
namespace LeanK6.ColoredSpheres.Braid
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

variable {k J : Type*} [Field k] [Ring J] [HopfAlgebra k J]

namespace BuildDouble
open LeanK6.GroundField LeanK6.Power.Half.Double LeanK6.TraceBounds
variable {ι : Type*} [Fintype ι] {t : Table ι} {x : Slot ι → k} (P : Pair t x J)
  (G : Leg.Generates k P.R P.A)
  (M : Leg.Model (baseLeg t x) (Bialgebra.comulAlgHom k J) (Bialgebra.counitAlgHom k J)
    (HopfAlgebra.antipode k) P.R)
  (U : Leg.Model (dualLeg t x) (Bialgebra.comulAlgHom k J) (Bialgebra.counitAlgHom k J)
    (HopfAlgebra.antipode k) P.A)

private theorem rotate {X : Type*} [AddCommMonoid X] (P : ι → ι → ι → ι → X) :
    (∑ a, ∑ c, ∑ g, ∑ z, P a c g z) =
    ∑ z, ∑ a, ∑ c, ∑ g, P a c g z := by
  symm
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_comm

include M in
theorem inter_R (h : ι) :
    (∑ i, P.A i ⊗ₜ[k] P.R i) * Coalgebra.comul (P.R h) =
      TensorProduct.comm k J J (Coalgebra.comul (P.R h)) * (∑ i, P.A i ⊗ₜ[k] P.R i) := by
  have dh : Coalgebra.comul (R:=k) (P.R h) =
      ∑ a, ∑ c, GroundField.comul x h a c • (P.R a ⊗ₜ[k] P.R c) := M.delta h
  conv_lhs =>
    simp only [dh,Finset.mul_sum,mul_smul_comm]
  conv_rhs =>
    simp only [dh,map_sum,map_smul,TensorProduct.comm_tmul,Finset.sum_mul,smul_mul_assoc]
  simp only [Finset.sum_mul,Finset.mul_sum,Algebra.TensorProduct.tmul_mul_tmul,P.mul,
    TensorProduct.tmul_sum,TensorProduct.tmul_smul,Finset.smul_sum,smul_smul]
  rw [rotate,rotate (fun a c g z =>
    (GroundField.comul x h a c * (t.mulCoeff a g z : k)) • ((P.R c * P.A g) ⊗ₜ[k] P.R z))]
  refine Finset.sum_congr rfl fun z _ => ?_
  simpa only [TensorProduct.sum_tmul,← TensorProduct.smul_tmul'] using
    congrArg (fun f => f ⊗ₜ[k] P.R z) (P.mixed h z)

include U in
theorem inter_A (h : ι) :
    (∑ i, P.A i ⊗ₜ[k] P.R i) * Coalgebra.comul (P.A h) =
      TensorProduct.comm k J J (Coalgebra.comul (P.A h)) * (∑ i, P.A i ⊗ₜ[k] P.R i) := by
  have dh : Coalgebra.comul (R:=k) (P.A h) =
      ∑ a, ∑ c, (t.mulCoeff a c h : k) • (P.A a ⊗ₜ[k] P.A c) := U.delta h
  conv_lhs =>
    simp only [dh,Finset.mul_sum,mul_smul_comm]
  conv_rhs =>
    simp only [dh,map_sum,map_smul,TensorProduct.comm_tmul,Finset.sum_mul,smul_mul_assoc]
  simp only [Finset.sum_mul,Finset.mul_sum,Algebra.TensorProduct.tmul_mul_tmul,P.co,
    TensorProduct.sum_tmul,← TensorProduct.smul_tmul',Finset.smul_sum,smul_smul]
  rw [rotate,rotate (fun a c g z =>
    ((t.mulCoeff a c h : k) * GroundField.comul x z g c) • (P.A z ⊗ₜ[k] (P.A a * P.R g)))]
  refine Finset.sum_congr rfl fun z _ => ?_
  conv_lhs => enter [2,a]; rw [Finset.sum_comm]
  conv_rhs =>
    rw [Finset.sum_comm]
    enter [2,c]
    rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  simpa only [TensorProduct.tmul_sum,TensorProduct.tmul_smul,mul_comm] using
    congrArg (fun f => P.A z ⊗ₜ[k] f) (P.mixed z h).symm

end BuildDouble

end LeanK6.ColoredSpheres.Braid


end
