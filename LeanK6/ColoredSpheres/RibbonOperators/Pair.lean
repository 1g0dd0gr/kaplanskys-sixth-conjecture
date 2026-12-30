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

public import LeanK6.Algebra.Antipode.Realization

@[expose] public section

/-! # Tensor products of modules: action, intertwiners, reassociation -/
noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
namespace LeanK6.PeriodMaps.InvariantIntegral
open LeanK6.TraceBounds.Diagonal
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

variable {k J : Type*} [Field k] [Ring J] [HopfAlgebra k J]

variable {X Y Z : Type*} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  [AddCommGroup Z] [Module k Z] (a : J →ₐ[k] Module.End k X)
  (b : J →ₐ[k] Module.End k Y) (c : J →ₐ[k] Module.End k Z)

def pair : J →ₐ[k] Module.End k (X ⊗[k] Y) :=
  (pairAction a b).comp (Bialgebra.comulAlgHom k J)

theorem pair_eq (g : J) : pair a b g = pairAction a b (comul g) := rfl

theorem pair_apply {g : J} (r : Repr k g (J × J)) (x : X) (y : Y) :
    pair a b g (x ⊗ₜ[k] y) = ∑ i ∈ r.index, a (r.left i) x ⊗ₜ[k] b (r.right i) y := by
  rw [pair_eq,← r.eq,map_sum,LinearMap.sum_apply]
  simp only [pairAction_tmul]

def Equivariant (f : X →ₗ[k] Y) : Prop := ∀ g x, f (a g x) = b g (f x)

theorem lift_left (f : X →ₗ[k] Y) (hf : Equivariant a b f) :
    Equivariant (pair a c) (pair b c) (f.rTensor Z) := by
  intro g z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x y =>
    rw [pair_apply a c (ℛ k g),LinearMap.rTensor_tmul,pair_apply b c (ℛ k g),map_sum]
    simp only [LinearMap.rTensor_tmul,hf _ _]

theorem lift_right (f : X →ₗ[k] Y) (hf : Equivariant a b f) :
    Equivariant (pair c a) (pair c b) (f.lTensor Z) := by
  intro g z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x y =>
    rw [pair_apply c a (ℛ k g),LinearMap.lTensor_tmul,pair_apply c b (ℛ k g),map_sum]
    simp only [LinearMap.lTensor_tmul,hf _ _]

theorem pair_map {W : Type*} [AddCommGroup W] [Module k W] (d : J →ₐ[k] Module.End k W)
    (f : X →ₗ[k] Y) (g : Z →ₗ[k] W)
    (hf : Equivariant a b f) (hg : Equivariant c d g) :
    Equivariant (pair a c) (pair b d) (TensorProduct.map f g) := by
  intro t z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x y =>
    rw [pair_apply a c (ℛ k t),TensorProduct.map_tmul,pair_apply b d (ℛ k t),map_sum]
    simp only [TensorProduct.map_tmul,hf _ _,hg _ _]

def acts (x : X) : J →ₗ[k] X :=
  (LinearMap.applyₗ x).comp a.toLinearMap

theorem acts_apply (x : X) (h : J) : acts a x h = a h x := rfl

theorem assoc_eq (g : J) (x : X) (y : Y) (z : Z) :
    TensorProduct.assoc k X Y Z (pair (pair a b) c g ((x ⊗ₜ[k] y) ⊗ₜ[k] z)) =
      pair a (pair b c) g (x ⊗ₜ[k] (y ⊗ₜ[k] z)) := by
  let r := ℛ k g
  have h := congrArg (TensorProduct.map (acts a x) (TensorProduct.map (acts b y) (acts c z)))
    (sum_tmul_tmul_eq r (fun i => ℛ k (r.left i)) (fun i => ℛ k (r.right i)))
  simp only [map_sum,TensorProduct.map_tmul,acts_apply] at h
  rw [pair_apply _ _ r,pair_apply _ _ r]
  simp_rw [fun i => pair_apply a b (ℛ k (r.left i)) x y,
    fun i => pair_apply b c (ℛ k (r.right i)) y z]
  simp only [TensorProduct.tmul_sum,TensorProduct.sum_tmul,map_sum,TensorProduct.assoc_tmul]
  exact h

theorem reassoc : Equivariant (pair (pair a b) c) (pair a (pair b c))
    (TensorProduct.assoc k X Y Z).toLinearMap := by
  intro g z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul w z =>
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [TensorProduct.add_tmul,map_add,hx,hy]
    | tmul x y =>
      simp only [LinearEquiv.coe_coe,TensorProduct.assoc_tmul,assoc_eq]

theorem equiv_symm (e : X ≃ₗ[k] Y) (h : Equivariant a b e.toLinearMap) :
    Equivariant b a e.symm.toLinearMap := by
  intro g y
  apply e.injective
  change e (e.symm _) = e _
  rw [e.apply_symm_apply]
  exact ((congrArg (b g) (e.apply_symm_apply y)).symm.trans (h _ _).symm)

end LeanK6.PeriodMaps.InvariantIntegral

