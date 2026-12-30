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

public import LeanK6.Algebra.Double.Radical

@[expose] public section

/-!
# Semisimplicity of an involutive Hopf algebra in characteristic zero

The proof uses right translations of the regular trace form and the
involutivity of the antipode.
-/

noncomputable section
namespace LeanK6.TraceBounds

open Module Coalgebra HopfAlgebra TensorProduct LeanK6.RegularTrace

variable {K H : Type*} [Field K] [Ring H] [HopfAlgebra K H]
local notation "S" => antipode K (A := H)

namespace Coregular

def contract (f : Dual K H) : H ⊗[K] H →ₗ[K] H :=
  (TensorProduct.rid K H).toLinearMap.comp (f.lTensor H)

theorem contract_apply (f : Dual K H) (x y : H) :
    contract f (x ⊗ₜ[K] y) = f y • x := by simp [contract]

def move (f : Dual K H) : Module.End K H := (contract f).comp comul

theorem move_apply (f : Dual K H) {x : H} (r : Repr K x (H × H)) :
    move f x = ∑ i ∈ r.index, f (r.right i) • r.left i := by
  rw [move,LinearMap.comp_apply,← r.eq,map_sum]
  simp only [contract_apply]

theorem move_counit (f : Dual K H) (x : H) :
    counit (R := K) (move f x) = f x := by
  let r := ℛ K x
  have h := congrArg f (sum_counit_smul r)
  rw [move_apply f r]
  simp only [map_sum,map_smul,smul_eq_mul,mul_comm] at h ⊢
  exact h

def atRight (f : Dual K H) (a : H) := f.comp (LinearMap.mulRight K a)

theorem move_prod (f : Dual K H) {x y : H} (q : Repr K x (H × H)) (r : Repr K y (H × H)) :
    move f (x*y) =
      ∑ i ∈ q.index, ∑ j ∈ r.index,
        f (q.right i * r.right j) • (q.left i * r.left j) := by
  rw [move,LinearMap.comp_apply,Bialgebra.comul_mul,← q.eq,← r.eq]
  simp only [Finset.sum_mul,Finset.mul_sum,map_sum,
    Algebra.TensorProduct.tmul_mul_tmul,contract_apply]
  rw [Finset.sum_comm]

/-- Moving a translation across right multiplication uses only the
ordinary antipode equation. -/
theorem move_times (f : Dual K H) (x : H) {y : H} (r : Repr K y (H × H)) :
    move f x * y = ∑ j ∈ r.index, move (atRight f (S (r.right j))) (x * r.left j) := by
  let q := ℛ K x
  rw [move_apply f q,Finset.sum_mul]
  simp_rw [fun j => move_prod (atRight f (S (r.right j))) q (ℛ K (r.left j))]
  rw [Finset.sum_comm (s := r.index)]
  refine Finset.sum_congr rfl fun i _ => ?_
  let T := (LinearMap.mulLeft K (q.left i)).comp
    (contract (f.comp (LinearMap.mulLeft K (q.right i))))
  have h := congrArg T (tensor_cancel r)
  simp only [T,map_sum,LinearMap.comp_apply,contract_apply,LinearMap.mulLeft_apply,
    mul_one,mul_smul_comm] at h
  simpa only [atRight,LinearMap.comp_apply,LinearMap.mulRight_apply,mul_assoc,smul_mul_assoc]
    using h.symm


variable {ι : Type*} [Fintype ι] (b : Basis ι K H)

def sec (f : Dual K H) (i : ι) := (f.comp (LinearMap.mulLeft K (b i))).comp S

theorem sec_sum (f : Dual K H) (x y : H) :
    (∑ i, b.coord i x * sec b f i y) = f (x * S y) := by
  have h := congrArg (atRight f (S y)) (b.sum_repr x)
  simpa only [map_sum,map_smul,smul_eq_mul,Basis.coord_apply,sec,atRight,LinearMap.comp_apply,
    LinearMap.mulLeft_apply,LinearMap.mulRight_apply] using h

theorem atRight_eq (f : Dual K H) (y a : H) :
    move (atRight f (S y)) a = ∑ i, sec b f i y • move (b.coord i) a := by
  let r := ℛ K a
  simp only [move_apply _ r,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm (s := Finset.univ)]
  simp only [← Finset.sum_smul,mul_comm (sec _ _ _ _),sec_sum,atRight,
    LinearMap.comp_apply,LinearMap.mulRight_apply]

theorem conjugate (f : Dual K H) (x : H) :
    Algebra.lmul K H (move f x) = ∑ i,
      (move (b.coord i) * Algebra.lmul K H x) * move (sec b f i) := by
  ext y
  let r := ℛ K y
  change move f x * y = _
  rw [move_times f x r]
  simp_rw [fun j => atRight_eq b f (r.right j) (x*r.left j)]
  rw [Finset.sum_comm]
  simp only [LinearMap.sum_apply,Module.End.mul_apply,move_apply _ r,map_sum,map_smul]
  rfl

theorem reverse (hs : Function.Involutive S) {y : H} {J : Type*} (r : Repr K y J) :
    ∑ i ∈ r.index, r.right i * S (r.left i) = counit (R := K) y • (1:H) := by
  have h := congrArg S (sum_mul_antipode_eq_smul r)
  simpa only [map_sum,antipode_product K,hs _,map_smul,antipode_one] using h

theorem sum_cancel (hs : Function.Involutive S) {y : H} (r : Repr K y (H × H)) :
    ∑ i ∈ r.index, ∑ j ∈ (ℛ K (r.left i)).index,
      (ℛ K (r.left i)).left j ⊗ₜ[K]
        (r.right i * S ((ℛ K (r.left i)).right j)) =
      y ⊗ₜ[K] (1:H) := by
  let M := ((LinearMap.mul' K H).comp ((S).lTensor H)).comp (TensorProduct.comm K H H).toLinearMap
  have he := congrArg (M.lTensor H)
    (sum_tmul_tmul_eq r (fun i => ℛ K (r.left i)) (fun i => ℛ K (r.right i)))
  simp only [M,map_sum,LinearMap.lTensor_tmul,LinearMap.comp_apply,LinearMap.mul'_apply,
    LinearEquiv.coe_toLinearMap,TensorProduct.comm_tmul] at he
  rw [he]
  simp only [← TensorProduct.tmul_sum,reverse hs]
  simpa only [map_sum,LinearMap.lTensor_tmul, Algebra.linearMap_apply,Algebra.smul_def,mul_one,map_one]
    using congrArg ((Algebra.linearMap K H).lTensor H) (sum_tmul_counit_eq r)

theorem total (hs : Function.Involutive S) (f : Dual K H) :
    (∑ i, move (sec b f i) * move (b.coord i)) = f 1 • (1 : Module.End K H) := by
  ext y
  let r := ℛ K y
  have h := congrArg (contract f) (sum_cancel hs r)
  simp only [map_sum, contract_apply] at h
  simp only [LinearMap.sum_apply,Module.End.mul_apply,LinearMap.smul_apply,Module.End.one_apply,
    move_apply _ r,map_sum,map_smul]
  rw [Finset.sum_comm]
  conv_lhs =>
    enter [2,i]
    simp only [move_apply _ (ℛ K (r.left i)), Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul,sec_sum]
  exact h

variable [Module.Finite K H]

theorem invariant (hs : Function.Involutive S) (f : Dual K H) (x : H) :
    reg K H (move f x) = f 1 * reg K H x := by
  let B := Module.finBasis K H
  let T := LinearMap.trace K H
  let X := Algebra.lmul K H x
  change T (Algebra.lmul K H (move f x)) = f 1 * T X
  rw [conjugate B,map_sum]
  calc
    _ = ∑ i, T ((move (sec B f i) * move (B.coord i)) * X) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_assoc (move (sec B f i))]
      exact LinearMap.trace_mul_comm K _ _
    _ = _ := by
      rw [← map_sum, ← Finset.sum_mul, total B hs, smul_mul_assoc, one_mul, map_smul,smul_eq_mul]

theorem jacobson [CharZero K] (hs : Function.Involutive S) (f : Dual K H)
    {x : H} (hx : x ∈ Ring.jacobson H) : move f x ∈ Ring.jacobson H := by
  rw [jacobson_iff_reg K] at hx ⊢
  intro y
  have h (z : H) : reg K H (x*z) = 0 := by rw [reg_comm,hx]
  rw [reg_comm,move_times f x (ℛ K y),map_sum]
  simp only [invariant hs,h,mul_zero,Finset.sum_const_zero]

theorem eps_zero {x : H} (hx : x ∈ Ring.jacobson H) : counit (R := K) x = 0 := by
  haveI : IsArtinianRing H := IsArtinianRing.of_finite K H
  rw [← Ideal.jacobson_bot] at hx
  obtain ⟨n,hn⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := H)
  have hx' : IsNilpotent x := by
    refine ⟨n,?_⟩
    have h := Ideal.pow_mem_pow hx n
    rw [hn] at h
    exact h
  exact (hx'.map (Bialgebra.counitAlgHom K H)).eq_zero

end Coregular

open Coregular

/-- The coregular translations preserve the radical. The counit thus
annihilates all translates of a radical element, i.e. every linear
functional vanishes on it. -/
theorem semisimple_of_involutive [CharZero K] [Module.Finite K H]
    (hs : Function.Involutive (antipode K (A := H))) : IsSemisimpleRing H := by
  haveI : IsArtinianRing H := IsArtinianRing.of_finite K H
  rw [IsArtinianRing.isSemisimpleRing_iff_jacobson]
  apply bot_unique
  intro x hx
  change x = 0
  let b := Module.finBasis K H
  apply b.ext_elem
  intro i
  have h := eps_zero (K := K) (Coregular.jacobson hs (b.coord i) hx)
  rw [move_counit] at h
  simpa only [map_zero,Finsupp.zero_apply,Basis.coord_apply] using h

end LeanK6.TraceBounds
