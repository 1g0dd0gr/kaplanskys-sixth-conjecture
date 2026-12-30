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

public import LeanK6.Algebra.Antipode.Radford

@[expose] public section

/-! Cyclic symmetry of the normalized integral. The normalized dual
functional is S-invariant by the distinguished group-like calculation.
Its induced *symmetric* pairing (x,y) ↦ Λ(x S(y)) has inverse tensor Δe. -/
noncomputable section
open LeanK6.RegularTrace
open Module Coalgebra HopfAlgebra TensorProduct
namespace LeanK6.PeriodMaps.InvariantIntegral
open LeanK6.TraceBounds.AntipodeTrace LeanK6.RegularTrace
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

variable {k J : Type*} [Field k] [Ring J] [HopfAlgebra k J]
local notation "S" => antipode k (A := J)
local notation "ε" => counit (R := k) (A := J)
local notation "Λ" => dualTrace k (H := J)
variable (E : Integral k J) [FiniteDimensional k J] [CharZero k]
variable (hs : Function.Involutive (antipode k (A := J)))

include E hs in
theorem distinguished_trivial : E.distinguished = 1 := by
  letI : Nontrivial J := ⟨0,E.e,fun he => by
    have h := E.eps; rw [← he,map_zero] at h; exact zero_ne_one h⟩
  have hn : Λ 1 ≠ 0 := by
    have h : square k (H := J) = 1 := LinearMap.ext hs
    rw [dualTrace_apply,map_one,one_mul,h,LinearMap.trace_one]
    exact Nat.cast_ne_zero.mpr finrank_pos.ne'
  exact smul_right_injective _ hn ((E.side_dualTrace 1).symm.trans (side_unit _))

include E hs in
theorem dual_antipode (x : J) : Λ (S x) = Λ x := by
  rw [← E.trace_shift,distinguished_trivial E hs,mul_one]

include E hs in
theorem symmetric (x y : J) : Λ (x * S y) = Λ (y * S x) := by
  rw [← dual_antipode E hs (x * S y),antipode_product k,hs y]

omit [CharZero k] in
include hs in
theorem expand_pair (r : Repr k E.e (J × J)) (x : J) :
    (∑ i ∈ r.index, Λ (r.right i * S x) • r.left i) = x := by
  have H := congrArg S (E.expand (S x) r)
  simpa only [map_sum,map_smul,show ∀ t : J, S (S t) = t from fun t => hs t] using H

omit [CharZero k] in
include hs in
theorem resolution (r : Repr k E.e (J × J)) :
    comul (R := k) E.e =
      ∑ i ∈ r.index, ∑ j ∈ r.index, Λ (r.right j * S (r.right i)) •
        (r.left i ⊗ₜ[k] r.left j) := by
  rw [← r.eq]
  apply Finset.sum_congr rfl
  intro i _
  conv_lhs => rw [← expand_pair E hs r (r.right i),TensorProduct.tmul_sum]
  simp only [TensorProduct.tmul_smul]

include hs in
theorem cocommutative :
    TensorProduct.comm k J J (comul E.e) = comul E.e := by
  let r := ℛ k E.e
  rw [resolution E hs r,map_sum,Finset.sum_comm]
  simp only [map_sum,map_smul,TensorProduct.comm_tmul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [symmetric E hs]

end LeanK6.PeriodMaps.InvariantIntegral
