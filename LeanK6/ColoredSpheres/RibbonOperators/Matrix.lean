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

public import LeanK6.ColoredSpheres.RibbonOperators.Double
public import LeanK6.ColoredSpheres.RibbonOperators.Inverse

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5400

/-! # The presented double carries its canonical universal R-matrix -/
noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
namespace LeanK6.ColoredSpheres.Braid
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

variable {k J : Type*} [Field k] [Ring J] [HopfAlgebra k J]

namespace BuildDouble
open LeanK6.Power.Half LeanK6.GroundField LeanK6.Power.Half.Double LeanK6.TraceBounds
variable {ι : Type*} [Fintype ι] {t : Table ι} {x : Slot ι → k} (P : Pair t x J)
  (G : Leg.Generates k P.R P.A)
  (M : Leg.Model (baseLeg t x) (Bialgebra.comulAlgHom k J) (Bialgebra.counitAlgHom k J)
    (HopfAlgebra.antipode k) P.R)
  (U : Leg.Model (dualLeg t x) (Bialgebra.comulAlgHom k J) (Bialgebra.counitAlgHom k J)
    (HopfAlgebra.antipode k) P.A)

include M U G in
theorem inter (g : J) :
    (∑ i, P.A i ⊗ₜ[k] P.R i) * Coalgebra.comul g =
      TensorProduct.comm k J J (Coalgebra.comul g) * (∑ i, P.A i ⊗ₜ[k] P.R i) := by
  let d := Bialgebra.comulAlgHom k J
  let e := (Algebra.TensorProduct.comm k J J).toAlgHom.comp d
  let R := ∑ i, P.A i ⊗ₜ[k] P.R i
  refine G.induct (m := fun u => R * d u = e u * R) ?_ (inter_R P M) (inter_A P U) ?_ ?_ g
  · intro c
    rw [AlgHom.commutes,AlgHom.commutes]
    exact (Algebra.commutes c R).symm
  · intro u v hu hv
    rw [map_mul,map_mul,← mul_assoc,hu,mul_assoc,hv,← mul_assoc]
  · intro u v hu hv
    rw [map_add,map_add,mul_add,add_mul,hu,hv]

include U in
theorem left :
    (∑ i, Coalgebra.comul (R:=k) (P.A i) ⊗ₜ[k] P.R i) =
    ∑ i, ∑ j, (P.A i ⊗ₜ[k] P.A j) ⊗ₜ[k] (P.R i * P.R j) := by
  have dh (i : ι) : Coalgebra.comul (R:=k) (P.A i) =
      ∑ a, ∑ c, (t.mulCoeff a c i : k) • (P.A a ⊗ₜ[k] P.A c) := U.delta i
  simp only [dh,P.mul,TensorProduct.sum_tmul,TensorProduct.tmul_sum,← TensorProduct.smul_tmul',
    TensorProduct.tmul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

include M in
theorem right :
    (∑ i, P.A i ⊗ₜ[k] Coalgebra.comul (R:=k) (P.R i)) =
    ∑ i, ∑ j, (P.A i * P.A j) ⊗ₜ[k] (P.R j ⊗ₜ[k] P.R i) := by
  have dh (i : ι) : Coalgebra.comul (R:=k) (P.R i) =
      ∑ a, ∑ c, GroundField.comul x i a c • (P.R a ⊗ₜ[k] P.R c) := M.delta i
  simp only [dh,P.co,TensorProduct.sum_tmul,TensorProduct.tmul_sum,← TensorProduct.smul_tmul',
    TensorProduct.tmul_smul]
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

def canonical (G : Leg.Generates k P.R P.A)
    (M : Leg.Model (baseLeg t x) (Bialgebra.comulAlgHom k J) (Bialgebra.counitAlgHom k J)
      (HopfAlgebra.antipode k) P.R)
    (U : Leg.Model (dualLeg t x) (Bialgebra.comulAlgHom k J) (Bialgebra.counitAlgHom k J)
      (HopfAlgebra.antipode k) P.A) : Crossing k J :=
  Crossing.reindex P.A P.R (inter P G M U) (left P U) (right P M)
    (by
      have h (i : ι) : Coalgebra.counit (R:=k) (P.A i) = (t.unitCoeff i : k) := U.eps i
      simp only [h,P.unit])
    (by
      have h (i : ι) : Coalgebra.counit (R:=k) (P.R i) = GroundField.counit x i := M.eps i
      simp only [h,P.counital])

variable {H β : Type*} [Ring H] [HopfAlgebra k H] [DecidableEq ι]
  [Fintype β] [DecidableEq β]

def Rmatrix (b : Basis ι k H) (hb : Fits b t)
    (hs : Function.Involutive (HopfAlgebra.antipode k (A:=H)))
    (c : Basis β k (Presented t (read b))) :
    letI := DoubleOperations.hopf b hb hs c
    Crossing k (Presented t (read b)) := by
  letI := DoubleOperations.hopf b hb hs c
  exact canonical (universal t (read b)) (DoubleOperations.generates b)
    (DoubleOperations.r_model b hb hs c) (DoubleOperations.a_model b hb hs c)

variable (b : Basis ι k H) (hb : Fits b t)
    (hs : Function.Involutive (HopfAlgebra.antipode k (A:=H)))
    (c : Basis β k (Presented t (read b)))

theorem Rmatrix_raw :
    letI := DoubleOperations.hopf b hb hs c
    (Rmatrix b hb hs c).raw = ∑ i, genA t (read b) i ⊗ₜ[k] genR t (read b) i := by
  letI := DoubleOperations.hopf b hb hs c
  exact (Fintype.equivFin ι).symm.sum_comp
    (fun i => genA t (read b) i ⊗ₜ[k] genR t (read b) i)

theorem Rmatrix_invRaw :
    letI := DoubleOperations.hopf b hb hs c
    (Rmatrix b hb hs c).invRaw =
      ∑ i, HopfAlgebra.antipode k (genA t (read b) i) ⊗ₜ[k] genR t (read b) i := by
  letI := DoubleOperations.hopf b hb hs c
  exact (Fintype.equivFin ι).symm.sum_comp
    (fun i => HopfAlgebra.antipode k (genA t (read b) i) ⊗ₜ[k] genR t (read b) i)

theorem Rmatrix_invRaw_right :
    letI := DoubleOperations.hopf b hb hs c
    (Rmatrix b hb hs c).invRaw =
      ∑ i, genA t (read b) i ⊗ₜ[k] HopfAlgebra.antipode k (genR t (read b) i) := by
  letI := DoubleOperations.hopf b hb hs c
  rw [← (Rmatrix b hb hs c).inv_right (DoubleOperations.square b hb hs c)]
  exact (Fintype.equivFin ι).symm.sum_comp
    (fun i => genA t (read b) i ⊗ₜ[k] HopfAlgebra.antipode k (genR t (read b) i))

end BuildDouble

end LeanK6.ColoredSpheres.Braid

end
