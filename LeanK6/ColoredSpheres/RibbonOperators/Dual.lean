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

public import LeanK6.ColoredSpheres.RibbonOperators.Word

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Every contragredient is represented by an ordinary letter -/
noncomputable section
open LeanK6.RegularTrace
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

variable {I : Type w} (C : I → Label k J) {n : ℕ} {d : Fin n → ℕ} (e : J ≃ₐ[k] SplitAlg k d)
  (T : Crossing k J)

open scoped Matrix
local notation "S" => antipode k (A:=J)

def contragredient (i : Fin n) : J →ₐ[k] Matrix (Fin (d i)) (Fin (d i)) k :=
  AlgHom.ofLinearMap
    ((Matrix.transposeLinearEquiv _ _ k k).toLinearMap.comp ((slot e i).toLinearMap.comp S))
    (by change (slot e i (S 1))ᵀ = 1; simp)
    (by intro x y; change (slot e i (S (x*y)))ᵀ = (slot e i (S x))ᵀ * (slot e i (S y))ᵀ
        rw [antipode_product k,map_mul,Matrix.transpose_mul])

def dualAct (i : Fin n) : J →ₐ[k] Module.End k (Fin (d i) → k) :=
  Matrix.toLinAlgEquiv'.toAlgHom.comp (contragredient e i)

theorem dualAct_apply (i : Fin n) (g : J) (x : Fin (d i) → k) :
    dualAct e i g x = (e (S g) i)ᵀ.mulVec x := rfl

theorem dualAct_surj (hs : Function.Involutive (HopfAlgebra.antipode k (A:=J))) (i : Fin n) :
    Function.Surjective (dualAct e i) := by
  intro f
  obtain ⟨A,rfl⟩ := Matrix.toLinAlgEquiv'.surjective f
  obtain ⟨g,hg⟩ := slot_surj e i Aᵀ
  refine ⟨S g,?_⟩
  change Matrix.toLinAlgEquiv' (slot e i (S (S g)))ᵀ = _
  rw [hs,hg,Matrix.transpose_transpose]

theorem simple_surj (i : Fin n) : Function.Surjective (simple e i) := by
  exact Matrix.toLinAlgEquiv'.surjective.comp (slot_surj e i)

variable {X : Type*} [AddCommGroup X] [Module k X]
theorem transitive {m : ℕ} (a : J →ₐ[k] Module.End k (Fin m → k)) (ha : Function.Surjective a)
    {x : Fin m → k} (hx : x ≠ 0) (y : Fin m → k) : ∃ g, a g x = y := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hx
  change x j ≠ 0 at hj
  let F := (x j)⁻¹ • (LinearMap.proj (R:=k) (φ:=fun _ : Fin m => k) j).smulRight y
  obtain ⟨g,hg⟩ := ha F
  refine ⟨g,?_⟩
  rw [hg]
  change (x j)⁻¹ • x j • y = y
  rw [inv_smul_smul₀ hj]

def coord (i : Fin n) (j : Fin (d i)) : (Fin (d i) → k) →ₗ[k] J :=
  e.symm.toLinearMap.comp ((LinearMap.single k (fun l => Matrix (Fin (d l)) (Fin (d l)) k) i).comp
    (LinearMap.flip (vecMulVecBilin k k) (Pi.single j 1)))

theorem coord_apply (i : Fin n) (j : Fin (d i)) (x : Fin (d i) → k) :
    coord e i j x = e.symm (Pi.single i (Matrix.vecMulVec x (Pi.single j 1))) := rfl

theorem coord_equiv (i : Fin n) (j : Fin (d i)) (g : J) (x : Fin (d i) → k) :
    coord e i j (simple e i g x) = g * coord e i j x := by
  apply e.injective
  simp only [coord_apply,map_mul,AlgEquiv.apply_symm_apply,← Pi.single_mul_right,
    Matrix.mul_vecMulVec]
  rfl

theorem coord_sum : (∑ i, ∑ j, coord e i j (Pi.single j 1)) = 1 := by
  have h (i : Fin n) : (∑ j : Fin (d i), Matrix.vecMulVec
      (Pi.single j (1 : k)) (Pi.single j 1)) = 1 := by
    ext a b
    simp [Matrix.sum_apply,Matrix.vecMulVec_apply,Pi.single_apply,Matrix.one_apply]
  simp only [coord_apply,← map_sum]
  let L (i : Fin n) : Matrix (Fin (d i)) (Fin (d i)) k →ₗ[k] SplitAlg k d :=
    LinearMap.single k (fun l => Matrix (Fin (d l)) (Fin (d l)) k) i
  change e.symm (∑ i, ∑ j : Fin (d i), L i (Matrix.vecMulVec (Pi.single j 1) (Pi.single j 1))) = 1
  simp only [← map_sum,h]
  exact (congrArg e.symm (LinearMap.sum_single_apply (fun l => Matrix (Fin (d l)) (Fin (d l)) k) (1 : SplitAlg k d))).trans (map_one e.symm)

theorem classify [∀ i, NeZero (d i)] (hs : Function.Involutive (HopfAlgebra.antipode k (A:=J))) (i : Fin n) :
    ∃ (j : Fin n) (f : (Fin (d j) → k) ≃ₗ[k] (Fin (d i) → k)),
      Equivariant (simple e j) (dualAct e i) f.toLinearMap := by
  obtain ⟨y,hy⟩ := exists_ne (0 : Fin (d i) → k)
  let b := dualAct e i
  have ht : ∃ j, ∃ l : Fin (d j), ∃ z, b (coord e j l z) y ≠ 0 := by
    by_contra! he
    apply hy
    calc
      y = b 1 y := by rw [map_one]; rfl
      _ = 0 := by rw [← coord_sum e]; simp only [map_sum,LinearMap.sum_apply,he,Finset.sum_const_zero]
  obtain ⟨j,l,z,hz⟩ := ht
  let f := (acts b y).comp (coord e j l)
  have hf : Equivariant (simple e j) b f := by
    intro g x
    simp only [f,LinearMap.comp_apply,acts_apply,coord_equiv,map_mul,mul_apply_eq_comp]
  have hi : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).mpr ?_
    intro x hx
    by_contra h
    obtain ⟨g,hg⟩ := transitive _ (simple_surj e j) h z
    apply hz
    change f z = 0
    rw [← hg,hf,hx,map_zero]
  have hu : Function.Surjective f := by
    intro x
    obtain ⟨g,hg⟩ := transitive _ (dualAct_surj e hs i) (show f z ≠ 0 from hz) x
    exact ⟨simple e j g z,(hf g z).trans hg⟩
  exact ⟨j,LinearEquiv.ofBijective f ⟨hi,hu⟩,hf⟩

variable [∀ i, NeZero (d i)] (hs : Function.Involutive (HopfAlgebra.antipode k (A:=J))) (i : Fin n)
def duality : Fin n := (classify e hs i).choose
def dualIso : (Fin (d (duality e hs i)) → k) ≃ₗ[k] (Fin (d i) → k) :=
  (classify e hs i).choose_spec.choose

theorem dualIso_equiv :
    Equivariant (simple e (duality e hs i)) (dualAct e i) (dualIso e hs i).toLinearMap :=
  (classify e hs i).choose_spec.choose_spec

end RibbonOperators
end LeanK6.ColoredSpheres.Braid

