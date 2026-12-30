/-
Copyright (c) 2026 1goddogr. All rights reserved.
Released under the Apache License, Version 2.0.
SPDX-License-Identifier: Apache-2.0
Authors: 1goddogr

Source: 1goddogr, "Kaplansky's sixth conjecture",
Hexagon 2612.01429v1 (December 12, 2026).
https://hexagonmath.org/2612.01429v1
-/
/-
The inverse regular-trace pairing in a product of matrix blocks.
-/
module

public import LeanK6.ColoredSpheres.InvariantHomology.Average

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 5100
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

namespace Divisibility.InvariantHomology
open Module Coalgebra HopfAlgebra TensorProduct
open LeanK6.ColoredSpheres LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators
open LeanK6.PeriodMaps.InvariantIntegral LeanK6.TraceBounds.Diagonal LeanK6.TraceBounds.AntipodeTrace
open LeanK6.ColoredSpheres.Braid.Tails
variable {k J : Type*} [Field k] [Ring J] [HopfAlgebra k J]

namespace MatrixBlocks
variable {A : Type*} [Ring A] [Algebra k A] {n : ℕ} {d : Fin n → ℕ}
  (E : A ≃ₐ[k] Π i, Matrix (Fin (d i)) (Fin (d i)) k)
local notation "Idx" => (Σ i, Fin (d i) × Fin (d i))

def units : Basis Idx k A :=
  (Pi.basis fun i => Matrix.stdBasis k (Fin (d i)) (Fin (d i))).map E.symm.toLinearEquiv

theorem units_image (i : Fin n) (p q : Fin (d i)) :
    E (units E ⟨i,p,q⟩) = Pi.single i (Matrix.single p q 1) := by
  simp only [units,Basis.map_apply,AlgEquiv.toLinearEquiv_apply,AlgEquiv.apply_symm_apply,
    Pi.basis_apply,Matrix.stdBasis_eq_single]

theorem units_repr (i : Fin n) (p q : Fin (d i)) (a : A) :
    (units E).repr a ⟨i,p,q⟩ = E a i p q := by
  rw [units,Basis.map_repr,LinearEquiv.trans_apply,Pi.basis_repr]
  change (Matrix.stdBasis k (Fin (d i)) (Fin (d i))).repr (E a i) (p,q) = _
  simp [Matrix.stdBasis]

theorem block_trace (i : Fin n) (a : A) :
    (∑ t : Fin (d i) × Fin (d i), (units E).repr (a * units E ⟨i,t⟩) ⟨i,t⟩) =
      (d i : k) * (E a i).trace := by
  rw [Fintype.sum_prod_type,Matrix.trace,Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [units_repr,map_mul,Pi.mul_apply,units_image,Pi.single_eq_same,
    Matrix.mul_single_apply_same,mul_one,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,Matrix.diag_apply,nsmul_eq_mul]

theorem regular_trace (a : A) : reg k A a = ∑ i, (d i : k) * (E a i).trace := by
  change LinearMap.trace k A (Algebra.lmul k A a) = _
  rw [LinearMap.trace_eq_matrix_trace k (units E),Matrix.trace,Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.diag_apply,LinearMap.toMatrix_apply]
  exact block_trace E i a

/-- On the i-th block the dual of Eₚq is E_qₚ / dᵢ. -/
def dual (x : Idx) : A := (d x.1 : k)⁻¹ • units E ⟨x.1,x.2.2,x.2.1⟩

theorem dual_pairing [CharZero k] (hd : ∀ i, NeZero (d i)) (x : Idx) (a : A) :
    reg k A (dual E x * a) = (units E).repr a x := by
  rcases x with ⟨i,p,q⟩
  change reg k A (((d i : k)⁻¹ • units E ⟨i,q,p⟩) * a) = _
  rw [smul_mul_assoc,map_smul,regular_trace E,Finset.sum_eq_single i]
  · rw [map_mul,Pi.mul_apply,units_image,Pi.single_eq_same,Matrix.trace_single_mul,one_smul,
      smul_eq_mul,inv_mul_cancel_left₀,units_repr]
    exact Nat.cast_ne_zero.mpr (hd i).out
  · intro j _ h
    rw [map_mul,Pi.mul_apply,units_image,Pi.single_eq_of_ne h,zero_mul,Matrix.trace_zero,mul_zero]
  · intro h
    exact (h (Finset.mem_univ _)).elim

end MatrixBlocks
end Divisibility.InvariantHomology
