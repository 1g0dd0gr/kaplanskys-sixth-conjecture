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

public import LeanK6.Algebra.Antipode.Integral
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.Data.Fintype.Pigeonhole

public section

/-! # The distinguished group-like element and fourth power of the antipode

For a normalized two-sided integral in H we obtain the fourth-power formula
by comparing the translated twisted trace with its composite with S.
Finite order follows from the finiteness of the spectra of translations.
-/

noncomputable section
namespace LeanK6.TraceBounds.AntipodeTrace
open Module Coalgebra HopfAlgebra TensorProduct LeanK6.RegularTrace Coregular

variable {K H : Type*} [Field K] [Ring H] [HopfAlgebra K H]
local notation "S" => antipode K (A := H)
local notation "ε" => counit (R := K) (A := H)
local notation "Λ" => dualTrace K (H := H)

theorem dual_sep {x y : H} [Module.Finite K H] (h : ∀ f : Dual K H, f x = f y) :
    x = y := by
  apply (Module.finBasis K H).ext_elem
  intro i
  exact h ((Module.finBasis K H).coord i)

theorem side_eval (f g : Dual K H) (x : H) :
    f (side g x) = conv g f x := by
  rw [side_apply _ (ℛ K x),conv_apply,map_sum]
  simp only [map_smul,smul_eq_mul]

theorem move_eval (f g : Dual K H) (x : H) :
    f (move g x) = conv f g x := by
  rw [move_apply _ (ℛ K x),conv_apply,map_sum]
  simp only [map_smul,smul_eq_mul,mul_comm]

theorem move_conv [Module.Finite K H] (f g : Dual K H) (x : H) :
    move (conv f g) x = move f (move g x) := by
  apply dual_sep (K := K)
  intro l
  rw [move_eval,move_eval,← conv_assoc,← move_eval]

theorem side_comul (f : Dual K H) {x : H} (r : Repr K x (H × H)) :
    comul (R := K) (side f x) =
      ∑ i ∈ r.index, (side f (r.left i)) ⊗ₜ[K] r.right i := by
  have h := congrArg ((TensorProduct.lid K (H ⊗[K] H)).toLinearMap.comp
    (f.rTensor (H ⊗[K] H)))
    (sum_tmul_tmul_eq r (fun i => ℛ K (r.left i)) (fun i => ℛ K (r.right i)))
  simp only [map_sum,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearMap.rTensor_tmul,
    TensorProduct.lid_tmul] at h
  rw [side_apply _ r,map_sum]
  simp_rw [fun i => side_apply f (ℛ K (r.left i)), map_smul,
    fun i => (ℛ K (r.right i)).eq.symm]
  simp only [TensorProduct.sum_tmul,TensorProduct.smul_tmul',
    Finset.smul_sum]
  exact h.symm

theorem side_unit (f : Dual K H) : side f 1 = f 1 • (1 : H) := by
  rw [side,LinearMap.comp_apply,Bialgebra.comul_one,Algebra.TensorProduct.one_def,
    LinearMap.comp_apply,LinearMap.rTensor_tmul,LinearEquiv.coe_toLinearMap,TensorProduct.lid_tmul]

theorem side_antipode (f : Dual K H) (x : H) :
    side f (S x) = S (move (f.comp S) x) := by
  rw [side,LinearMap.comp_apply,antipode_comul,move_apply _ (ℛ K x)]
  simp only [map_sum,map_smul,LinearMap.comp_apply,LinearMap.rTensor_tmul,LinearEquiv.coe_toLinearMap,
    TensorProduct.lid_tmul]

theorem move_antipode (f : Dual K H) (x : H) :
    move f (S x) = S (side (f.comp S) x) := by
  rw [move,LinearMap.comp_apply,antipode_comul,side_apply _ (ℛ K x)]
  simp only [map_sum,map_smul,LinearMap.comp_apply,contract_apply]

namespace Integral

variable (E : Integral K H) [Module.Finite K H]

/-- Uniqueness of the left integral on the dual, normalized at e. -/
theorem unique_left (f : Dual K H)
    (hf : ∀ x, move f x = f x • (1:H)) (x : H) :
    f x = f E.e * Λ x := by
  let r := ℛ K E.e
  have hs : side (f.comp S) E.e = f E.e • (1:H) := by
    apply E.antipode_bijective.1
    rw [← move_antipode,hf,E.antipode_e,map_smul,antipode_one]
  have he := congrArg f (E.expand x r)
  have ha := congrArg (atRight Λ x) hs
  rw [side_apply _ r] at ha
  simp only [map_sum,map_smul,LinearMap.comp_apply,atRight,LinearMap.mulRight_apply,
    smul_eq_mul,one_mul,mul_comm] at ha he ⊢
  exact he.symm.trans ha

/-- The distinguished element g with (Λ ⊗ id)Δ(x) = Λ(x)g. -/
@[expose] def distinguished : H := side Λ E.e

local notation "G" => distinguished E

theorem side_dualTrace (x : H) :
    side Λ x = Λ x • G := by
  apply dual_sep (K := K)
  intro f
  have h (z : H) : move (conv Λ f) z = conv Λ f z • (1 : H) := by
    rw [move_conv,dualTrace_move,move_eval]
  rw [side_eval,E.unique_left _ h x,map_smul,smul_eq_mul,mul_comm]
  exact congrArg (fun a => Λ x * a) (side_eval f Λ E.e).symm

theorem group_eps : ε G = 1 := by
  rw [distinguished,side_eval]
  have he : conv Λ ε = Λ := convUnit_right Λ
  rw [he,E.trace_e]

theorem group_like : comul (R := K) G = G ⊗ₜ[K] G := by
  let r := ℛ K E.e
  have h := side_comul Λ r
  simp only [E.side_dualTrace, TensorProduct.smul_tmul,← TensorProduct.tmul_sum] at h
  rw [← side_apply Λ r,E.trace_e,one_smul] at h
  exact h

theorem group_mul : G * S G = 1 := by
  have h := mul_antipode_lTensor_comul_apply (R := K) G
  rw [E.group_like,LinearMap.lTensor_tmul,LinearMap.mul'_apply,E.group_eps,map_one] at h
  exact h

theorem mul_group : S G * G = 1 := by
  have h := mul_antipode_rTensor_comul_apply (R := K) G
  rw [E.group_like,LinearMap.rTensor_tmul,LinearMap.mul'_apply,E.group_eps,map_one] at h
  exact h

end Integral
end LeanK6.TraceBounds.AntipodeTrace
end

/-! # Fourth power of the antipode and periodicity for a normalized integral -/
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

theorem trace_shift (x : H) : Λ (x * G) = Λ (S x) := by
  let T := atRight Λ G
  have hr (y : H) : side T y = T y • (1:H) := by
    let r := ℛ K y
    have he : side T y * G = side Λ (y * G) := by
      rw [side_apply _ r,Finset.sum_mul,side,LinearMap.comp_apply,
        Bialgebra.comul_mul,← r.eq,E.group_like]
      simp only [map_sum,Finset.sum_mul,Algebra.TensorProduct.tmul_mul_tmul,
        LinearMap.comp_apply,LinearMap.rTensor_tmul,LinearEquiv.coe_toLinearMap,TensorProduct.lid_tmul,
        smul_mul_assoc, T, atRight,LinearMap.mulRight_apply]
    have eq := congrArg (fun z => z * S G) he
    simp only [mul_assoc, E.group_mul, mul_one,E.side_dualTrace,smul_mul_assoc] at eq
    exact eq
  have hl (y : H) : move (T.comp S) y = T.comp S y • (1:H) := by
    apply E.antipode_bijective.1
    rw [← side_antipode,hr,map_smul,antipode_one]
    rfl
  have ht : T.comp S E.e = 1 := by
    rw [LinearMap.comp_apply,E.antipode_e]
    change Λ (E.e * G) = 1
    rw [E.right,E.group_eps,one_smul,E.trace_e]
  obtain ⟨y,rfl⟩ := E.antipode_surjective x
  have h := E.unique_left _ hl y
  have hw := dualTrace_twist (K := K) y 1
  rw [ht,one_mul] at h
  rw [mul_one,one_mul] at hw
  exact h.trans hw

theorem fourth (x : H) : G * σ (σ x) = x * G := by
  apply sub_eq_zero.mp
  apply E.separates
  intro y
  rw [mul_sub,← mul_assoc,← mul_assoc,map_sub,← dualTrace_twist,← mul_assoc,
    E.trace_shift,E.trace_shift,antipode_product K,antipode_product K]
  exact sub_eq_zero.mpr (dualTrace_twist (S x) (S y)).symm

theorem order_group : ∃ r : ℕ, 0 < r ∧ G^r = 1 := by
  classical
  let b := Module.finBasis K H
  have he (n : ℕ) : ε (G^n) = 1 := by
    change Bialgebra.counitAlgHom K H (G^n) = 1
    rw [map_pow, show Bialgebra.counitAlgHom K H G = 1 from E.group_eps, one_pow]
  have hc (n : ℕ) : comul (R := K) (G^n) = (G^n) ⊗ₜ[K] (G^n) := by
    change Bialgebra.comulAlgHom K H (G^n) = _
    rw [map_pow, show Bialgebra.comulAlgHom K H G = G ⊗ₜ[K] G from E.group_like,
      Algebra.TensorProduct.tmul_pow]
  let p (n : ℕ) (i : Fin (finrank K H)) : (move (b.coord i)).Eigenvalues :=
    ⟨b.coord i (G^n), End.hasEigenvalue_of_hasEigenvector (x := G^n)
      ⟨End.mem_eigenspace_iff.mpr (by rw [move,LinearMap.comp_apply,hc,contract_apply]),
       fun eq => one_ne_zero ((he n).symm.trans (by rw [eq,map_zero]))⟩⟩
  obtain ⟨m,n,hmn,hp⟩ := Finite.exists_ne_map_eq_of_infinite p
  have hpow : G^m = G^n := by
    apply b.ext_elem
    intro i
    exact congrArg Subtype.val (congrFun hp i)
  have h (u v : ℕ) (huv : u < v) (ha : G^u = G^v) : ∃ r : ℕ, 0 < r ∧ G^r = 1 := by
    refine ⟨v-u, Nat.sub_pos_of_lt huv, ?_⟩
    have co : Commute (S G) G := E.mul_group.trans E.group_mul.symm
    have hinv : (S G)^u * G^u = 1 := by rw [← co.mul_pow,E.mul_group,one_pow]
    have hstep := congrArg (fun z => (S G)^u * z) ha
    have hv : G^v = G^u * G^(v-u) := by rw [← pow_add,Nat.add_sub_of_le huv.le]
    rw [hinv,hv,← mul_assoc,hinv,one_mul] at hstep
    exact hstep.symm
  rcases lt_or_gt_of_ne hmn with hl|hl
  · exact h m n hl hpow
  · exact h n m hl hpow.symm

include E in
theorem periodic : ∃ r : ℕ, 0 < r ∧ σ ^ r = 1 := by
  obtain ⟨n,hn,he⟩ := E.order_group
  have h (j : ℕ) (x : H) : G^j * (σ ^ (j*2)) x = x * G^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.succ_mul, add_comm (j*2), pow_add σ, pow_succ G j, mul_assoc, mul_apply_eq_comp,
          pow_two, mul_apply_eq_comp, E.fourth, ← mul_assoc,ih,mul_assoc]
  refine ⟨n*2,by omega,?_⟩
  ext x
  simpa only [he,one_mul,mul_one,one_apply_eq_self] using h n x

end Integral
end LeanK6.TraceBounds.AntipodeTrace

end

/-! # The square of the antipode is inner, by the Frobenius reconstruction formula -/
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

include E in
theorem reg_factor : ∃ P : H, ∀ x : H, Λ (x * P) = reg K H x := by
  let r := ℛ K E.e
  let u := ∑ i ∈ r.index, reg K H (S (r.left i)) • r.right i
  refine ⟨σ u,fun x => ?_⟩
  have eq := congrArg (reg K H) (E.expand x r)
  rw [← dualTrace_twist]
  simpa only [u,Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,smul_eq_mul,mul_comm] using eq

include E in
theorem inner [CharZero K] [IsSemisimpleRing H] :
    ∃ A B : H, A * B = 1 ∧ B * A = 1 ∧ ∀ x : H, σ x = A * x * B := by
  obtain ⟨P,hP⟩ := E.reg_factor
  have hin : Function.Injective (LinearMap.mulRight K P) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    change x * P = 0 at hx
    apply reg_separates (K := K)
    intro y
    rw [← hP,mul_assoc,hx,mul_zero,map_zero]
  obtain ⟨Q,hQ⟩ := LinearMap.injective_iff_surjective.mp hin 1
  change Q * P = 1 at hQ
  refine ⟨Q,P,hQ,hin (by simp only [LinearMap.mulRight_apply,mul_assoc,hQ,mul_one,one_mul]),?_⟩
  intro x
  have eq : P * σ x = x * P := by
    apply sub_eq_zero.mp
    apply E.separates
    intro y
    rw [mul_sub,← mul_assoc,← mul_assoc,map_sub,← dualTrace_twist,← mul_assoc,
      hP,hP,reg_comm K,sub_self]
  rw [mul_assoc,← eq,← mul_assoc,hQ,one_mul]

include E in
theorem inner_periodic [CharZero K] [IsSemisimpleRing H] :
    ∃ (A B : H) (m : ℕ), A * B = 1 ∧ B * A = 1 ∧ (∀ x : H, σ x = A * x * B) ∧
      0 < m ∧ ∀ x : H, x * A^m = A^m * x := by
  obtain ⟨A,B,hab,hba,eq⟩ := E.inner
  obtain ⟨m,hm,hp⟩ := E.periodic
  have comm (n : ℕ) (x : H) : (σ ^ n) x * A^n = A^n * x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ' σ,mul_apply_eq_comp,eq,pow_succ' A, mul_assoc,← mul_assoc B,
        hba,one_mul,mul_assoc,ih,mul_assoc]
  exact ⟨A,B,m,hab,hba,eq,hm,fun x => by simpa only [hp,one_apply_eq_self] using comm m x⟩

end Integral
end LeanK6.TraceBounds.AntipodeTrace
