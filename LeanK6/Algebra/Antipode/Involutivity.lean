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

public import LeanK6.Algebra.Antipode.Regular
public import LeanK6.Algebra.Antipode.Positive
public import LeanK6.Algebra.Antipode.Equivariance
public import Mathlib.Analysis.Complex.Polynomial.Basic

public section

/-!
# Involutivity of the antipode in the multiplication table
-/
noncomputable section
namespace LeanK6.TraceBounds.AntipodeTrace
open Module Coalgebra HopfAlgebra TensorProduct LeanK6.RegularTrace Coregular
set_option maxHeartbeats 500000

variable {K H : Type*} [Field K] [Ring H] [HopfAlgebra K H]
local notation "S" => antipode K (A := H)
local notation "ε" => counit (R := K) (A := H)
local notation "Λ" => dualTrace K (H := H)
local notation "σ" => square K (H := H)

variable {n : ℕ} {d : Fin n → ℕ}
open LeanK6.GroundField

theorem involutive_split [CharZero K] [IsAlgClosed K] [∀ i, NeZero (d i)]
    (φ : K →+* ℂ) (e : H ≃ₐ[K] SplitAlg K d) : Function.Involutive S := by
  let : Module.Finite K H := Module.Finite.of_basis (splitBasis e)
  let := semisimple_of_split e
  obtain ⟨E⟩ := exists_integral (K := K) (H := H)
  have hs : σ * σ = 1 := E.involutive_square e φ
  let R := move (reg K H)
  let N := (finrank K H : K)
  have hone : (1 : H) ≠ 0 := by
    intro h
    have hh := congrArg (Coalgebra.counit (R := K)) h
    rw [Bialgebra.counit_one,map_zero] at hh
    exact one_ne_zero hh
  have hN : N ≠ 0 := by
    have : Nontrivial H := ⟨1,0,hone⟩
    exact Nat.cast_ne_zero.mpr (Module.finrank_pos (R := K) (M := H)).ne'
  have hT : IsIdempotentElem (N⁻¹ • R) := by
    change (N⁻¹ • R) * (N⁻¹ • R) = N⁻¹ • R
    have rr : R * R = N • R := move_reg_mul
    rw [smul_mul_assoc,mul_smul_comm,rr,inv_smul_smul₀ hN]
  have hc : Commute σ (N⁻¹ • R) := by
    show σ * (N⁻¹ • R) = (N⁻¹ • R) * σ
    rw [smul_mul_assoc,mul_smul_comm,E.reg_commutes.eq]
  have h : LinearMap.trace K H σ =
      N * LinearMap.trace K H (σ * (N⁻¹ • R)) := by
    rw [mul_smul_comm,map_smul,smul_eq_mul,← mul_assoc,mul_inv_cancel₀ hN,one_mul]
    rw [show R = move (reg K H) from rfl,E.trace_translate hs,E.reg_e,one_mul]
  have eq := trace_divides σ _ hs hT hc h (E.trace_ne_zero e φ) 1 hone square_one
  exact fun x => LinearMap.congr_fun eq x

theorem table_of_involutive {J : Type*} [Fintype J] [DecidableEq J]
    (b : Basis J K H) (hs : Function.Involutive S) :
    Diagonal.InvolutiveTable (Diagonal.table b) := by
  intro a c
  have h : S (b a) = ∑ z, b.coord z (S (b a)) • b z := (b.sum_repr _).symm
  have he := congrArg (b.coord c) (hs (b a))
  rw [h] at he
  simp only [map_sum,map_smul,smul_eq_mul,Basis.coord_apply,Basis.repr_self_apply] at he
  exact he

/-- The semisimple algebra over the algebraic closure of the rationals
has an involutive antipode, with no extra table identities as input. -/
theorem involutive_table (hd : ∀ i, NeZero (d i))
    (x : Slot (BlockIx d) → AlgebraicClosure ℚ) (hx : Valid (matrixTable d) x) :
    Diagonal.InvolutiveTable x := by
  let φ := (IsAlgClosed.lift : AlgebraicClosure ℚ →ₐ[ℚ] ℂ).toRingHom
  let := hd
  let e : SplitAlg (AlgebraicClosure ℚ) d ≃ₐ[AlgebraicClosure ℚ] SplitAlg (AlgebraicClosure ℚ) d :=
    AlgEquiv.refl
  let c := splitBasis e
  have hc := split_fits e
  let := hopfOfTable c (matrixTable d) x hc hx
  have he : Diagonal.table c = x := coordinates_hopfOfTable c _ x hc hx
  rw [← he]
  exact table_of_involutive c (involutive_split φ e)


open MvPolynomial

/-- In the split model, the identity S² = id holds over every
characteristic-zero field. Its entries are rational polynomials in the
Hopf table, so vanishing on the points over the algebraic closure of
the rationals suffices by the strong Nullstellensatz. -/
theorem involutive_table_charZero [CharZero K] (hd : ∀ i, NeZero (d i))
    (x : Slot (BlockIx d) → K) (hx : Valid (matrixTable d) x) :
    Diagonal.InvolutiveTable x := by
  intro a c
  let : Algebra ℚ K := (Rat.castHom K).toAlgebra
  let I := hopfIdeal ℚ (matrixTable d)
  let p : MvPolynomial (Slot (BlockIx d)) ℚ :=
    (∑ z, GroundField.antipode X a z * GroundField.antipode X z c) -
      (if a = c then 1 else 0)
  have hp : p ∈ I.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := AlgebraicClosure ℚ)]
    intro y hy
    have hv := (mem_zeroLocus_hopfIdeal_iff ℚ (matrixTable d) y).mp hy
    simpa only [p, map_sub, map_sum, map_mul, GroundField.antipode, aeval_X,
      apply_ite (aeval (R := ℚ) y), map_one, map_zero, sub_eq_zero] using involutive_table hd y hv a c
  have hzero := (radical_le_vanishingIdeal_zeroLocus (K := K) I hp) x
    ((mem_zeroLocus_hopfIdeal_iff ℚ (matrixTable d) x).mpr hx)
  simpa only [p, map_sub, map_sum, map_mul, GroundField.antipode, aeval_X,
    apply_ite (aeval (R := ℚ) x), map_one, map_zero, sub_eq_zero] using hzero

/-- Involutivity of the antipode in the original Hopf algebra. -/
theorem antipode_involutive [CharZero K] [IsAlgClosed K] [FiniteDimensional K H]
    [IsSemisimpleRing H] : Function.Involutive (HopfAlgebra.antipode K (A := H)) := by
  obtain ⟨m, sizes, hd, ⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed K H
  let b := splitBasis e
  apply Diagonal.involutive_of_table b
  apply involutive_table_charZero hd
  apply (laws_iff_valid b _ _ _ _ (split_fits e)).mp
  exact ⟨Bialgebra.comul_one, Bialgebra.mul_compr₂_comul, Bialgebra.counit_one,
    Bialgebra.mul_compr₂_counit, Coalgebra.coassoc, Coalgebra.rTensor_counit_comp_comul,
    Coalgebra.lTensor_counit_comp_comul, HopfAlgebra.mul_antipode_rTensor_comul,
    HopfAlgebra.mul_antipode_lTensor_comul⟩

end LeanK6.TraceBounds.AntipodeTrace
