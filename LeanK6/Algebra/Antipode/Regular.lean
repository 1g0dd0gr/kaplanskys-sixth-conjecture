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
public import LeanK6.Algebra.Antipode.Represent

public section

/-! # An idempotent from the regular character without assuming involutivity -/
noncomputable section
namespace LeanK6.TraceBounds.AntipodeTrace
open Module Coalgebra HopfAlgebra TensorProduct LeanK6.RegularTrace Coregular
set_option maxHeartbeats 500000

variable {K H : Type*} [Field K] [Ring H] [HopfAlgebra K H]
local notation "S" => antipode K (A := H)
local notation "ε" => counit (R := K) (A := H)
local notation "Λ" => dualTrace K (H := H)
local notation "σ" => square K (H := H)

variable {ι : Type*} [Fintype ι] (b : Basis ι K H)
local notation "R" => reg K H
local notation "N" => (finrank K H : K)

theorem reg_cancel {y : H} (r : Repr K y (H × H)) :
    ∑ i ∈ r.index, ∑ j ∈ (ℛ K (r.left i)).index,
       R (r.right i * S ((ℛ K (r.left i)).right j)) • (ℛ K (r.left i)).left j =
    R 1 • y := by
  let T := (LinearMap.mul' K H).comp ((S).rTensor H)
  have he := congrArg ((contract R).comp (T.lTensor H))
    (sum_tmul_tmul_eq r (fun i => ℛ K (r.left i)) (fun i => ℛ K (r.right i)))
  simp only [T,map_sum,LinearMap.lTensor_tmul,LinearMap.comp_apply,LinearMap.mul'_apply,
    LinearMap.rTensor_tmul, contract_apply] at he
  conv_lhs => enter [2,i,2,j]; rw [reg_comm]
  rw [he]
  simp only [← Finset.sum_smul,← map_sum,sum_antipode_mul_eq_smul,map_smul,smul_eq_mul]
  simp_rw [mul_comm _ (R 1),← smul_smul,← Finset.smul_sum]
  rw [Diagonal.right_counit]

theorem total_reg :
    (∑ i, move (sec b R i) * move (b.coord i)) = R 1 • (1 : Module.End K H) := by
  ext y
  let r := ℛ K y
  simp only [LinearMap.sum_apply,mul_apply_eq_comp,LinearMap.smul_apply,one_apply_eq_self,
    move_apply _ r,map_sum,map_smul]
  rw [Finset.sum_comm]
  conv_lhs =>
    enter [2,i]
    simp only [move_apply _ (ℛ K (r.left i)), Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul,sec_sum]
  exact reg_cancel r

variable [Module.Finite K H]

theorem reg_conv (x : H) :
    reg K H (move R x) = R 1 * reg K H x := by
  let B := Module.finBasis K H
  let T := LinearMap.trace K H
  let X := Algebra.lmul K H x
  change T (Algebra.lmul K H (move R x)) = R 1 * T X
  rw [conjugate B,map_sum]
  calc
    _ = ∑ i, T ((move (sec B R i) * move (B.coord i)) * X) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_assoc (move (sec B R i))]
      exact LinearMap.trace_mul_comm K _ _
    _ = _ := by
      rw [← map_sum, ← Finset.sum_mul, total_reg B, smul_mul_assoc, one_mul, map_smul,smul_eq_mul]

theorem reg_one : R 1 = N := by
  change LinearMap.trace K H (Algebra.lmul K H 1) = N
  rw [map_one,LinearMap.trace_one]

theorem move_reg_mul : move R * move R = N • move R := by
  have hr : conv R R = N • R := by
    ext x
    rw [← move_eval,reg_conv,reg_one]
    rfl
  ext x
  rw [mul_apply_eq_comp,← move_conv,hr,LinearMap.smul_apply,move_apply _ (ℛ K x),
      move_apply _ (ℛ K x),Finset.smul_sum]
  simp only [LinearMap.smul_apply,smul_eq_mul,smul_smul]

namespace Integral
variable (E : Integral K H)

theorem reg_e : R E.e = 1 := by
  have h : Algebra.lmul K H E.e = (ε).smulRight E.e := by
    ext x
    exact E.right x
  change LinearMap.trace K H (Algebra.lmul K H E.e) = 1
  rw [h,LinearMap.trace_smulRight,E.eps]

include E in
theorem reg_square (x : H) : R (σ x) = R x := by
  let e := LinearEquiv.ofBijective σ
    (E.antipode_bijective.comp E.antipode_bijective)
  have hm : Algebra.lmul K H (σ x) = e.conj (Algebra.lmul K H x) := by
    ext y
    obtain ⟨y,rfl⟩ := e.surjective y
    rw [LinearEquiv.conj_apply,LinearMap.comp_apply,LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap,LinearEquiv.coe_toLinearMap,e.symm_apply_apply]
    exact (square_mul x y).symm
  change LinearMap.trace K H (Algebra.lmul K H (σ x)) = LinearMap.trace K H (Algebra.lmul K H x)
  rw [hm,LinearMap.trace_conj']

include E in
theorem reg_commutes : Commute σ (move R) := by
  ext x
  let r := ℛ K x
  change σ (move R x) = move R (σ x)
  rw [move_apply _ r,move,LinearMap.comp_apply,square_comul r,map_sum,map_sum]
  simp only [map_smul,contract_apply,E.reg_square]

end Integral
end LeanK6.TraceBounds.AntipodeTrace

end

/-! # Trace divisibility for an involution with a nonzero fixed vector -/
noncomputable section
namespace LeanK6.TraceBounds.AntipodeTrace
open Module Coalgebra HopfAlgebra TensorProduct LeanK6.RegularTrace Coregular
set_option maxHeartbeats 500000

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V]

/-- If the trace of the involution is nonzero and is the dimension times its
trace against a commuting projector, the involution is scalar. -/
theorem trace_divides (J T : Module.End K V) (hj : J * J = 1)
    (ht : IsIdempotentElem T) (hc : Commute J T)
    (h : LinearMap.trace K V J = (finrank K V : K) * LinearMap.trace K V (J * T))
    (hz : LinearMap.trace K V J ≠ 0)
    (v : V) (hv : v ≠ 0) (hfixed : J v = v) : J = 1 := by
  let P := (2 : K)⁻¹ • (1 - J)
  have two : (2 : K) ≠ 0 := by norm_num
  have hp : IsIdempotentElem P := by
    have e : (1 - J) * (1 - J) = (2 : K) • (1 - J) := by
      simp only [sub_mul,mul_sub,hj,one_mul,mul_one,two_smul]
      abel
    change P * P = P
    dsimp [P]
    rw [smul_mul_assoc,mul_smul_comm,e,inv_smul_smul₀ two]
  have hpt : IsIdempotentElem (P*T) := by
    have hcomm : T * P = P * T := by
      simp only [P,mul_smul_comm,mul_sub,mul_one,smul_mul_assoc,sub_mul,one_mul,hc.eq]
    change P * T * (P * T) = P * T
    rw [← mul_assoc, mul_assoc P T P,hcomm, ← mul_assoc,hp.eq,mul_assoc,ht.eq]
  have hJ : J = 1 - (2:K) • P := by simp [P,smul_inv_smul₀ two]
  have hleft : LinearMap.trace K V J =
      (finrank K V : K) - 2 * finrank K (LinearMap.range P) := by
    rw [hJ,map_sub,LinearMap.trace_one,map_smul,smul_eq_mul,(LinearMap.IsIdempotentElem.isProj_range _ hp).trace]
  let z : ℤ := finrank K (LinearMap.range T) - 2 * (finrank K (LinearMap.range (P*T)) : ℤ)
  have hright : LinearMap.trace K V (J * T) = (z : K) := by
    rw [hJ,sub_mul,one_mul,smul_mul_assoc,map_sub,map_smul,smul_eq_mul,
      (LinearMap.IsIdempotentElem.isProj_range _ ht).trace,(LinearMap.IsIdempotentElem.isProj_range _ hpt).trace]
    simp [z]
  rw [hright] at h
  have hne : z ≠ 0 := by
    intro hh
    apply hz
    rw [h,hh,Int.cast_zero,mul_zero]
  have e : (finrank K V : ℤ) - 2 * (finrank K (LinearMap.range P) : ℤ) =
      (finrank K V : ℤ) * z := by
    apply Int.cast_injective (α := K)
    simpa only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat] using (hleft.symm.trans h)
  have hlt : finrank K (LinearMap.range P) < finrank K V := by
    apply lt_of_le_of_ne (LinearMap.range P).finrank_le
    intro he
    have hv' : v ∈ LinearMap.range P := by rw [Submodule.eq_top_of_finrank_eq he]; trivial
    have hf : P v = v := (LinearMap.IsIdempotentElem.isProj_range _ hp).mem_iff_map_id.mp hv'
    exact hv (by simpa [P,hfixed] using hf.symm)
  have hr : finrank K (LinearMap.range P) = 0 := by
    by_cases hh : 1 ≤ z
    · have hz' := mul_le_mul_of_nonneg_left hh (Int.natCast_nonneg (finrank K V))
      rw [mul_one] at hz'
      omega
    · have hz' := mul_le_mul_of_nonneg_left (show z ≤ -1 from by omega)
        (Int.natCast_nonneg (finrank K V))
      rw [mul_neg_one] at hz'
      omega
  have hzP := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hr)
  rw [hJ,hzP,smul_zero,sub_zero]

end LeanK6.TraceBounds.AntipodeTrace

end

/-! # The trace of the square composed with a coregular translation -/
noncomputable section
namespace LeanK6.TraceBounds.AntipodeTrace
open Module Coalgebra HopfAlgebra TensorProduct LeanK6.RegularTrace Coregular
set_option maxHeartbeats 500000

variable {K H : Type*} [Field K] [Ring H] [HopfAlgebra K H]
local notation "S" => antipode K (A := H)
local notation "ε" => counit (R := K) (A := H)
local notation "Λ" => dualTrace K (H := H)
local notation "σ" => square K (H := H)

namespace Integral
variable (E : Integral K H) [Module.Finite K H]
local notation "G" => distinguished E

theorem trace_expanded (T : Module.End K H) (r : Repr K E.e (H × H)) :
    LinearMap.trace K H T =
    ∑ i ∈ r.index, Λ (r.right i * T (S (r.left i))) := by
  have h : T = ∑ i ∈ r.index, ((Λ).comp (LinearMap.mulLeft K (r.right i))).smulRight
      (T (S (r.left i))) := by
    ext x
    have hh := congrArg T (E.expand x r)
    rw [map_sum] at hh
    simpa only [LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.comp_apply,
      LinearMap.mulLeft_apply,map_smul] using hh.symm
  conv_lhs => rw [h,map_sum]
  simp only [LinearMap.trace_smulRight,LinearMap.comp_apply,LinearMap.mulLeft_apply]

omit E [Module.Finite K H] in
theorem reverse_inverse (hs : σ * σ = 1) {x : H} (q : Repr K x (H × H)) :
    ∑ i ∈ q.index, q.right i * σ (S (q.left i)) = ε x • (1:H) := by
  have h := congrArg (σ) (congrArg S (sum_mul_antipode_eq_smul q))
  have h4 (z : H) : σ (S (S z)) = z := LinearMap.congr_fun hs z
  simpa only [map_sum,antipode_product K, square_mul,h4,map_smul,antipode_one,square_one] using h

theorem trace_translate (hs : σ * σ = 1) (f : Dual K H) :
    LinearMap.trace K H (σ * move f) = f E.e * LinearMap.trace K H σ := by
  let r := ℛ K E.e
  let T := ((LinearMap.mul' K H).comp (TensorProduct.comm K H H).toLinearMap).comp
    (((σ).comp S).rTensor H)
  have h := congrArg ((TensorProduct.lid K K).toLinearMap.comp
    (TensorProduct.map (f.comp S) ((Λ).comp T)))
    (sum_tmul_tmul_eq r (fun i => ℛ K (r.left i)) (fun i => ℛ K (r.right i)))
  simp only [T,map_sum,LinearMap.comp_apply,TensorProduct.map_tmul,LinearMap.rTensor_tmul,
    LinearEquiv.coe_toLinearMap,TensorProduct.comm_tmul,LinearMap.mul'_apply,TensorProduct.lid_tmul,
    smul_eq_mul] at h
  conv_rhs at h =>
    simp only [← Finset.mul_sum,← map_sum,reverse_inverse hs,map_smul,smul_eq_mul,
      ← mul_assoc,← Finset.sum_mul]
  have hε : (∑ i ∈ r.index, f (S (r.left i)) * ε (r.right i)) = f E.e := by
    have hx := congrArg (f.comp S) (Diagonal.right_counit r)
    simpa only [map_sum,map_smul,smul_eq_mul,LinearMap.comp_apply,E.antipode_e,
      mul_comm] using hx
  rw [hε, dualTrace_apply,map_one,one_mul] at h
  rw [E.trace_expanded _ r]
  refine Eq.trans ?_ h
  simp only [mul_apply_eq_comp,move_antipode]
  simp only [fun i => side_apply (f.comp S) (ℛ K (r.left i)),map_sum,map_smul,
    Finset.mul_sum,mul_smul_comm,LinearMap.comp_apply,smul_eq_mul]

end Integral
end LeanK6.TraceBounds.AntipodeTrace
