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

public import LeanK6.ColoredSpheres.RibbonOperators.FactTensor
public import LeanK6.ColoredSpheres.RibbonOperators.DoubleBraidingEquivalence

@[expose] public section

/-!
# Factorizability of the reverse R-matrix
-/
noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
namespace LeanK6.ColoredSpheres.Braid
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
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

local notation "S" => antipode k (A:=J)

def revS (a : ι × ι) := P.A a.1 * S (P.R a.2)

def fwdS (a : ι × ι) := S (P.R a.1) * P.A a.2

include M in
theorem revS_span (hs : Function.Involutive S)
    (ha : Submodule.span k (Set.range (revMon P)) = ⊤) :
    Submodule.span k (Set.range (revS P)) = ⊤ := by
  apply eq_top_iff.mpr
  rw [← ha,Submodule.span_le]
  rintro _ ⟨⟨i,j⟩,rfl⟩
  change P.A i * P.R j ∈ _
  have h : P.R j = S (S (P.R j)) := (hs _).symm
  rw [h,M.anti]
  simp only [map_sum,map_smul,Finset.mul_sum,mul_smul_comm]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_range_self (i,a)))

include M in
theorem fwdS_span (hs : Function.Involutive S)
    (ha : Submodule.span k (Set.range (fwdMon P)) = ⊤) :
    Submodule.span k (Set.range (fwdS P)) = ⊤ := by
  apply eq_top_iff.mpr
  rw [← ha,Submodule.span_le]
  rintro _ ⟨⟨i,j⟩,rfl⟩
  change P.R i * P.A j ∈ _
  have h : P.R i = S (S (P.R i)) := (hs _).symm
  rw [h,M.anti]
  simp only [map_sum,map_smul,Finset.sum_mul,smul_mul_assoc]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_range_self (a,j)))

theorem reverse_bijective [Module.Finite k J] (hs : Function.Involutive S)
    (ht : Submodule.span k (Set.range (fwdMon P)) = ⊤) (hc : Fintype.card ι ^ 2 ≤ finrank k J) :
    Function.Bijective ((canonical P G M U).reverse hs).drinfeld := by
  refine bijective_of_orders _ (revS P) (fwdS P) (revS_span P M hs (revSpan P M U hs ht))
    (fwdS_span P M hs ht) ?_ ?_
  · simpa only [Fintype.card_prod,pow_two] using hc
  intro f
  let z := (Fintype.equivFin ι).symm
  let F := fun i j => f (P.A i * S (P.R j)) • (S (P.R i) * P.A j)
  rw [Fintype.sum_prod_type]
  change (∑ i, ∑ j, F (z i) (z j)) = ∑ i, ∑ j, F i j
  rw [← z.sum_comp (fun i => ∑ j, F i j)]
  exact Finset.sum_congr rfl fun i _ => z.sum_comp (F (z i))

variable {H β : Type*} [DecidableEq ι] [Ring H] [HopfAlgebra k H]
  [Fintype β] [DecidableEq β]

theorem doubled_surj (b : Basis ι k H) (hb : Fits b t)
    (hs : Function.Involutive (HopfAlgebra.antipode k (A:=H)))
    (c : Basis β k (Presented t (read b))) :
    letI := DoubleOperations.hopf b hb hs c
    Function.Surjective ((Rmatrix b hb hs c).doubled (DoubleOperations.square b hb hs c)).drinfeld := by
  letI := DoubleOperations.hopf b hb hs c
  haveI : Module.Finite k (Presented t (read b)) := finite_presented hb
  exact Crossing.product_factorizable _ _ (Rmatrix_bijective b hb hs c).2
    (@reverse_bijective k _ _ _ _ _ _ _ _ (universal t (read b)) (DoubleOperations.generates b)
      (DoubleOperations.r_model b hb hs c) (DoubleOperations.a_model b hb hs c) (finite_presented hb) (DoubleOperations.square b hb hs c)
      (span_top hb) (pbw_core b hb)).2

end BuildDouble
end LeanK6.ColoredSpheres.Braid
