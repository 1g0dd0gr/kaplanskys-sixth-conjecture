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

public import LeanK6.ColoredSpheres.Meridians.MonodromyConvolution

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# The regular meridian equals the dimension times the invariant projector

The proof uses the Hopf integrals, involutivity, and surjectivity of the Drinfeld map.
-/
noncomputable section
set_option maxHeartbeats 520000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4500
namespace LeanK6.IntegralTensors.RegularMeridian
open Module Coalgebra HopfAlgebra TensorProduct
open LeanK6.GroundField (SplitAlg BlockIx splitBasis)
open LeanK6.RegularTrace LeanK6.ColoredSpheres.Braid
open LeanK6.TraceBounds.AntipodeTrace
variable {K J : Type*} [Field K] [Ring J] [HopfAlgebra K J]
variable (T : Crossing K J)
local notation "S" => antipode K (A:=J)
local notation "ε" => counit (R:=K) (A:=J)

theorem counit_drinfeld (f : Dual K J) : ε (T.drinfeld f) = f 1 := by
  have h := congrArg f (congrArg (fun z => z * (∑ j, ε (T.r j) • T.l j)) T.counit_l)
  conv_rhs at h => rw [T.counit_r,one_mul]
  rw [← h]
  conv_rhs => rw [Finset.sum_mul]; simp only [Finset.mul_sum]
  simp only [T.drinfeld_apply,map_sum,map_smul,Bialgebra.counit_mul,smul_eq_mul,
    smul_mul_assoc,mul_smul_comm,mul_assoc,mul_left_comm,mul_comm]

theorem regular_eq (hs : Function.Involutive S) :
    dualTrace K (H:=J) = reg K J := by
  have h : square K (H:=J) = 1 := LinearMap.ext hs
  ext x
  rw [dualTrace_apply,h,mul_one]
  rfl

variable {n : ℕ} {d : Fin n → ℕ} (e : J ≃ₐ[K] SplitAlg K d)
def character (i : Fin n) : Dual K J :=
  (Matrix.traceLinearMap (Fin (d i)) K K).comp
    (((Pi.evalAlgHom K (fun i => Matrix (Fin (d i)) (Fin (d i)) K) i).comp e.toAlgHom).toLinearMap)

theorem character_apply (i : Fin n) (x : J) : character e i x = (e x i).trace := rfl

theorem regular_colors : reg K J = ∑ i, (d i : K) • character e i := by
  ext x
  change LinearMap.trace K J (Algebra.lmul K J x) = _
  rw [sandwich e x 1 _ (by intro y; rw [mul_one]; rfl)]
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,character_apply,map_one,
    Pi.one_apply,Matrix.trace_one,Fintype.card_fin,smul_eq_mul,mul_comm]

variable [Module.Finite K J] [CharZero K] (E : Integral K J)

include E in
theorem reg_cointegral (hs : Function.Involutive S) (f : Dual K J) :
    conv (reg K J) f = f 1 • reg K J := by
  have hR : reg K J 1 ≠ 0 := by
    letI : Nontrivial J := ⟨0,E.e,fun h => by
      have w := E.eps; rw [← h,map_zero] at w; exact zero_ne_one w⟩
    rw [reg_one]
    exact Nat.cast_ne_zero.mpr finrank_pos.ne'
  have h (x : J) := E.side_dualTrace x
  simp only [regular_eq hs] at h
  have he : E.distinguished = 1 :=
    smul_right_injective _ hR ((h 1).symm.trans (side_unit _))
  ext x
  rw [← side_eval,h,he,map_smul,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,mul_comm]

theorem regular_projector (hs : Function.Involutive S) (hb : Function.Surjective T.drinfeld) :
    T.drinfeld (reg K J) = (finrank K J : K) • E.e := by
  obtain ⟨f,hf⟩ := hb E.e
  have he : f 1 = 1 := by rw [← counit_drinfeld T,hf,E.eps]
  have h := drinfeld_conv T hs (reg K J) f (reg_comm K)
  rw [reg_cointegral E hs f,he,one_smul,hf,E.left,counit_drinfeld,reg_one] at h
  exact h

theorem projector {N : ℕ} (hN : finrank K J = N^2) (hs : Function.Involutive S)
    (hb : Function.Surjective T.drinfeld) :
    ∑ i, (d i : K) • T.drinfeld (character e i) = (N : K)^2 • E.e := by
  rw [← Nat.cast_pow,← hN,← regular_projector T E hs hb,regular_colors e,map_sum]
  simp only [map_smul]

end LeanK6.IntegralTensors.RegularMeridian
