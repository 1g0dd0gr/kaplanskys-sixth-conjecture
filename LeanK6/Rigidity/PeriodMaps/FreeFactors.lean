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

public import LeanK6.Rigidity.PeriodMaps.Balanced
public import LeanK6.ColoredSpheres.BarComplex.Orbit

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 8400
set_option maxRecDepth 4000

namespace LeanK6.ColoredSpheres.Orbit.Balanced
open Module TensorProduct
open scoped TensorProduct Classical

variable {k B M N I J : Type*} [Field k] [Ring B] [Algebra k B]
  [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]

variable {S : Type*}

def regular (k B S : Type*) [Field k] [Ring B] [Algebra k B] :
    B →ₐ[k] End k (S → B) where
  toFun b := (LinearMap.mul k B b).compLeft S
  map_zero' := by
    apply LinearMap.ext
    intro m
    funext s
    exact zero_mul (m s)
  map_one' := by
    apply LinearMap.ext
    intro m
    funext s
    exact one_mul (m s)
  map_add' a b := by
    apply LinearMap.ext
    intro m
    funext s
    exact add_mul a b (m s)
  map_mul' a b := by
    apply LinearMap.ext
    intro m
    funext s
    exact mul_assoc a b (m s)
  commutes' r := by
    apply LinearMap.ext
    intro m
    rw [Algebra.algebraMap_eq_smul_one (A := End k (S → B)),LinearMap.smul_apply]
    funext s
    exact (Algebra.smul_def r (m s)).symm

theorem regular_apply (b : B) (y : S → B) (s : S) : regular k B S b y s = b * y s := rfl

def Compatible (L : B →ₐ[k] End k M) (g : (S → B) →ₗ[k] M) : Prop :=
  ∀ b y, L b (g y) = g (regular k B S b y)

variable {L : B →ₐ[k] End k M} {g : (S → B) →ₗ[k] M}

theorem Compatible.left (h : Compatible L g) :
    LeftLinear (regular k B S) L g :=
  fun b y => (h b y).symm

theorem columns_linear [Fintype I] (x : I → J → B) : RightLinear (columns k x) := by
  intro a b
  funext j
  change ∑ i, x i j * (a i * b) = (∑ i, x i j * a i) * b
  simp only [Finset.sum_mul,mul_assoc]

variable [Fintype I] [Fintype J] (x : I → J → B)

def combine (h : Compatible L g) : (I → S → B) →ₗ[k] (J → M) :=
  (free J L).toLinearMap.comp
    ((tensor (columns_linear x) h.left).comp (free I (regular k B S)).symm.toLinearMap)

theorem combine_apply (h : Compatible L g) (c : I → S → B) (j : J) :
    combine x h c j = ∑ i, g (fun s => x i j * c i s) := by
  have col (i : I) : columns k x (Pi.single i 1) j = x i j := by
    change (∑ r, x r j * (Pi.single i 1 : I → B) r) = _
    simp [Pi.single_apply]
  change (free J L (tensor (columns_linear x) h.left
    (expand I (regular k B S) c))) j = _
  rw [expand_apply,map_sum,map_sum,Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tensor_pure,free_pure,col]
  exact h _ (c i)

theorem combine_injective {R : Type*} (h : Compatible L g)
    (hf : Function.Injective (columns k x)) (hg : Function.Injective g)
    (e : M ≃ₗ[k] (R → B)) (he : ∀ b m s, e (L b m) s = b * e m s) :
    Function.Injective (combine x h) := by
  intro c d eq
  apply (free I (regular k B S)).symm.injective
  apply tensor_injective (columns_linear x) h.left hf hg e he
  exact (free J L).injective eq

end LeanK6.ColoredSpheres.Orbit.Balanced
end
