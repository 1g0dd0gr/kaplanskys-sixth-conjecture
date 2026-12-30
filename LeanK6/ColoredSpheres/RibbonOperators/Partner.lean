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

public import LeanK6.ColoredSpheres.RibbonOperators.Dual

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # A nonzero invariant padding partner for each color -/
noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
namespace LeanK6.ColoredSpheres.Braid
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

namespace RibbonOperators
open LeanK6.GroundField LeanK6.PeriodMaps.InvariantIntegral
universe u v w
variable {k : Type u} {J : Type v} [Field k] [Ring J] [HopfAlgebra k J]

open scoped Matrix
local notation "S" => antipode k (A:=J)
variable {n : ℕ} {d : Fin n → ℕ} (e : J ≃ₐ[k] SplitAlg k d)

def coev (k : Type u) [Field k] (m : ℕ) :
    (Fin m → k) ⊗[k] (Fin m → k) :=
  ∑ j : Fin m, (Pi.single j (1:k)) ⊗ₜ[k] (Pi.single j (1:k))

theorem coev_ne (k : Type u) [Field k] (m : ℕ) [NeZero m] :
    coev k m ≠ 0 := by
  let l := LinearMap.proj (R:=k) (φ:=fun _ : Fin m => k) (0:Fin m)
  intro h
  have hh := congrArg ((LinearMap.mul' k k).comp (TensorProduct.map l l)) h
  simp [coev,l,Pi.single_apply] at hh

theorem col_expand {m : ℕ} (x : Fin m → k) :
    (∑ i, (x i) • (Pi.single i (1:k) : Fin m → k)) = x := by
  funext j; simp [Finset.sum_apply,Pi.single_apply]

theorem coev_transpose {m : ℕ} (M : Matrix (Fin m) (Fin m) k) :
    (Matrix.toLin' Mᵀ).lTensor (Fin m → k) (coev k m) =
      (Matrix.toLin' M).rTensor (Fin m → k) (coev k m) := by
  let basis := fun j : Fin m => (Pi.single j (1:k) : Fin m → k)
  have exp (R : Matrix (Fin m) (Fin m) k) (j : Fin m) :
      Matrix.toLin' R (basis j) = ∑ i, R i j • basis i := by
    refine Eq.trans ?_ (col_expand (fun i => R i j)).symm
    simp [Matrix.toLin'_apply,basis,Matrix.mulVec_single]; rfl
  simp only [coev,map_sum,LinearMap.lTensor_tmul,LinearMap.rTensor_tmul]
  change (∑ j, basis j ⊗ₜ[k] Matrix.toLin' Mᵀ (basis j)) =
    ∑ j, Matrix.toLin' M (basis j) ⊗ₜ[k] basis j
  simp only [exp,Matrix.transpose_apply,TensorProduct.tmul_sum,TensorProduct.sum_tmul,
    ← TensorProduct.tmul_smul,← TensorProduct.smul_tmul']
  exact Finset.sum_comm

theorem coev_fixed (i : Fin n) : coev k (d i) ∈ invSpace (pair (simple e i) (dualAct e i)) := by
  intro g
  let a := simple e i
  let b := dualAct e i
  let W := Fin (d i) → k
  let r := ℛ k g
  have h (x y : J) : TensorProduct.map (a x) (b y) (coev k (d i)) =
      (a (x * S y)).rTensor W (coev k (d i)) := by
    rw [show TensorProduct.map (a x) (b y) = ((a x).rTensor W).comp ((b y).lTensor W) by
      ext u v; rfl,LinearMap.comp_apply]
    have h' : (b y).lTensor W (coev k (d i)) = (a (S y)).rTensor W (coev k (d i)) :=
      coev_transpose (slot e i (S y))
    rw [h',map_mul]
    simp only [coev,map_sum,LinearMap.rTensor_tmul,mul_apply_eq_comp]
  rw [pair_eq,← r.eq,map_sum,LinearMap.sum_apply]
  change (∑ j ∈ r.index, TensorProduct.map (a (r.left j)) (b (r.right j)) (coev k (d i))) = _
  simp only [h]
  simp only [coev,map_sum,LinearMap.rTensor_tmul]
  rw [Finset.sum_comm,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← TensorProduct.sum_tmul,← LinearMap.sum_apply,← map_sum,sum_mul_antipode_eq_smul,
    map_smul,map_one,LinearMap.smul_apply,one_apply_eq_self,TensorProduct.smul_tmul']

theorem equiv_rid {X : Type*} [AddCommGroup X] [Module k X] (a : J →ₐ[k] Module.End k X) :
    Equivariant (pair a trivial) a (TensorProduct.rid k X).toLinearMap := by
  intro g u
  induction u using TensorProduct.inductionOn with
  | add u v hu hv => simp only [map_add,hu,hv]
  | tmul x y =>
    let r := ℛ k g
    have he : ∑ i ∈ r.index, counit (R:=k) (r.right i) • r.left i = g := by
      simpa only [map_sum,TensorProduct.rid_tmul,one_smul] using
        congrArg (TensorProduct.rid k J) (sum_tmul_counit_eq r)
    have ht := congrArg (acts a x) he
    simp only [map_sum,map_smul,acts_apply] at ht
    rw [pair_apply _ _ r,map_sum]
    simp only [LinearEquiv.coe_toLinearMap,TensorProduct.rid_tmul,trivial_apply,
      mul_comm _ y,mul_smul,map_smul]
    rw [← Finset.smul_sum,ht]

theorem partner [∀ i, NeZero (d i)] (hs : Function.Involutive S) (i : Fin n) :
    ∃ j, ∃ x : invSpace (word e [i,j]).act, x ≠ 0 := by
  let j := duality e hs i
  let α := (TensorProduct.rid k (Fin (d j) → k)).trans (dualIso e hs i)
  have ha : Equivariant (word e [j]).act (dualAct e i) α.toLinearMap := by
    intro g x
    exact (congrArg (dualIso e hs i) (equiv_rid (simple e j) g x)).trans
      (dualIso_equiv e hs i g _)
  let f := α.lTensor (Fin (d i) → k)
  have hf : Equivariant (word e [i,j]).act (pair (simple e i) (dualAct e i))
      f.toLinearMap := lift_right _ _ (simple e i) _ ha
  let h := onInvEquiv _ _ f hf
  let z := (⟨coev k (d i),coev_fixed e i⟩ :
    invSpace (pair (simple e i) (dualAct e i)))
  refine ⟨j,h.symm z,fun he => coev_ne k (d i) ?_⟩
  have he' : z = 0 := by
    apply h.symm.injective
    rw [he,LinearEquiv.map_zero]
  exact congrArg Subtype.val he'

end RibbonOperators
end LeanK6.ColoredSpheres.Braid
