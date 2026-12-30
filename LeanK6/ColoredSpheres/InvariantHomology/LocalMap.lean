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
Morphisms of local modules, the free functor and the counit as a module map.
-/
module

public import LeanK6.ColoredSpheres.InvariantHomology.Induce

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

namespace RightAction
variable {A U V : Type*} [Ring A] [Algebra k A] [AddCommGroup U] [Module k U]
  [AddCommGroup V] [Module k V]
  {ρ : J →ₐ[k] Module.End k A} {α : J →ₐ[k] Module.End k U} {β : J →ₐ[k] Module.End k V}
  {T : Crossing k J}

variable (M : RightAction ρ α)

variable (N : RightAction ρ β)

/-- Morphisms are k-linear maps commuting with J and with the right A-action. -/
def Hom : Submodule k (U →ₗ[k] V) where
  carrier := {f | Equivariant α β f ∧ ∀ u a, f (M.act u a) = N.act (f u) a}
  zero_mem' := ⟨fun g x => by simp,fun u a => by simp⟩
  add_mem' {f g} hf hg := by
    constructor
    · intro h x; rw [LinearMap.add_apply,hf.1 h,hg.1 h,LinearMap.add_apply,map_add]
    · intro x a
      rw [LinearMap.add_apply,hf.2,hg.2,LinearMap.add_apply,map_add,LinearMap.add_apply]
  smul_mem' c f hf := by
    constructor
    · intro h x; rw [LinearMap.smul_apply,hf.1 h,LinearMap.smul_apply,map_smul]
    · intro x a
      rw [LinearMap.smul_apply,hf.2,LinearMap.smul_apply,map_smul,LinearMap.smul_apply]

/-- Restriction to invariants, on morphisms. -/
def restrict : M.Hom N →ₗ[k] (invSpace α →ₗ[k] invSpace β) where
  toFun f := (f.val.comp (invSpace α).subtype).codRestrict _ (fun x g => by
    change β g (f.val x.val) = counit (R:=k) g • f.val x.val
    rw [← f.property.1 g,x.property _,map_smul])
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem restrict_apply (f : M.Hom N) (x : invSpace α) :
    (M.restrict N f x).val = f.val x.val := rfl

theorem natural (f : M.Hom N) (z : invSpace α ⊗[k] A) :
    f.val (M.evaluation z) = N.evaluation ((M.restrict N f).rTensor A z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | tmul x a => rw [LinearMap.rTensor_tmul,evaluation_tmul,evaluation_tmul,
      restrict_apply,f.property.2]

variable (H : ConnectedEtale ρ T)

/-- A free module map acts on its vector-space factor. -/
theorem freeMap_mem (f : U →ₗ[k] V) :
    f.rTensor A ∈ (free H U).Hom (free H V) := by
  constructor
  · intro g z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
    | tmul x a => rw [freeRep_tmul,LinearMap.rTensor_tmul,LinearMap.rTensor_tmul,freeRep_tmul]
  · intro z b
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,LinearMap.add_apply,map_add,hx,hy,map_add,map_add,
        LinearMap.add_apply]
    | tmul x a => rw [free_tmul,LinearMap.rTensor_tmul,LinearMap.rTensor_tmul,free_tmul]

def freeMap : (U →ₗ[k] V) →ₗ[k] (free H U).Hom (free H V) :=
  (LinearMap.rTensorHom A).codRestrict _ (freeMap_mem H)

/-- The counit is both equivariant and right linear. -/
theorem evaluation_mem :
    M.evaluation ∈ (free H (invSpace α)).Hom M := by
  constructor
  · intro g z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
    | tmul x a => rw [freeRep_tmul,evaluation_tmul,evaluation_tmul,M.fixed_action]
  · intro z b
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,LinearMap.add_apply,map_add,hx,hy,map_add,map_add,
        LinearMap.add_apply]
    | tmul x a => rw [free_tmul,evaluation_tmul,evaluation_tmul,M.assoc]

/-- A linear equivalence that is a module map gives a two-sided module isomorphism. -/
theorem inverse_mem (f : U ≃ₗ[k] V) (e : f.toLinearMap ∈ M.Hom N) :
    f.symm.toLinearMap ∈ N.Hom M := by
  constructor
  · intro g y; apply f.injective
    rw [LinearEquiv.coe_toLinearMap,f.apply_symm_apply]
    exact (show f (α g (f.symm y)) = β g y by
      simpa only [LinearEquiv.coe_toLinearMap,f.apply_symm_apply] using e.1 g (f.symm y)).symm
  · intro y b; apply f.injective
    rw [LinearEquiv.coe_toLinearMap,f.apply_symm_apply]
    exact (show f (M.act (f.symm y) b) = N.act y b by
      simpa only [LinearEquiv.coe_toLinearMap,f.apply_symm_apply] using e.2 (f.symm y) b).symm

variable {W : Type*} [AddCommGroup W] [Module k W] {γ : J →ₐ[k] Module.End k W}
  (P : RightAction ρ γ)

theorem comp_mem {g : V →ₗ[k] W} {f : U →ₗ[k] V} (hg : g ∈ N.Hom P) (hf : f ∈ M.Hom N) :
    g.comp f ∈ M.Hom P := by
  constructor
  · intro h x; rw [LinearMap.comp_apply,hf.1 h,hg.1 h,LinearMap.comp_apply]
  · intro x a; rw [LinearMap.comp_apply,hf.2,hg.2,LinearMap.comp_apply]

end RightAction
end Divisibility.InvariantHomology
