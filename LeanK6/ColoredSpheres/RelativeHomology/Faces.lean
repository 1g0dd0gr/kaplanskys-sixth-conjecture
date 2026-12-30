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

public import LeanK6.ColoredSpheres.RelativeHomology.Contract

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-! Adjacent and cyclic windows in tensor coordinates. -/
noncomputable section
open Module TensorProduct LinearMap HopfAlgebra Coalgebra
namespace LeanK6.PeriodMaps.Unpack
open LeanK6.ColoredSpheres.Bar
open scoped LeanK6.ColoredSpheres.Bar
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 5000
universe u v
variable {k : Type u} {B : Type v} [Field k] [Ring B] [Algebra k B]
open LeanK6.TraceBounds.AntipodeTrace LeanK6.ColoredSpheres Braid.RibbonOperators InvariantIntegral
variable {J : Type*} [Ring J] [HopfAlgebra k J] (τ : J →ₐ[k] Module.End k B)
theorem rot₃_apply (e a b c : B) :
    peel k B 2 (e ⊗ₜ[k] (a ⊗ₜ[k] (b ⊗ₜ[k] c))) = c ⊗ₜ[k] (e ⊗ₜ[k] (a ⊗ₜ[k] b)) := by
  have h := LinearEquiv.apply_symm_apply (peel k B 2) (c ⊗ₜ[k] (e ⊗ₜ[k] (a ⊗ₜ[k] b)))
  change peel k B 2 (sealedEnd k 2 (e ⊗ₜ[k] (a ⊗ₜ[k] b)) c) = _ at h
  rw [seal_next,seal_next,seal_zero] at h
  exact h

theorem slot₃_0 (e a b c : B) :
    face k B 2 0 (e ⊗ₜ[k] (a ⊗ₜ[k] (b ⊗ₜ[k] c))) = (e*a) ⊗ₜ[k] (b ⊗ₜ[k] c) := by
  change (merge k B (B ⊗[k] B)) (e ⊗ₜ[k] (a ⊗ₜ[k] (b ⊗ₜ[k] c))) = _
  rw [merge_apply]

theorem slot₃_1 (e a b c : B) :
    face k B 2 1 (e ⊗ₜ[k] (a ⊗ₜ[k] (b ⊗ₜ[k] c))) = e ⊗ₜ[k] ((a*b) ⊗ₜ[k] c) := by
  change ((merge k B (B)).lTensor B) (e ⊗ₜ[k] (a ⊗ₜ[k] (b ⊗ₜ[k] c))) = _
  rw [LinearMap.lTensor_tmul,merge_apply]

theorem slot₃_2 (e a b c : B) :
    face k B 2 2 (e ⊗ₜ[k] (a ⊗ₜ[k] (b ⊗ₜ[k] c))) = e ⊗ₜ[k] (a ⊗ₜ[k] (b*c)) := by
  change (((LinearMap.mul' k B).lTensor B).lTensor B) (e ⊗ₜ[k] (a ⊗ₜ[k] (b ⊗ₜ[k] c))) = _
  rw [LinearMap.lTensor_tmul,LinearMap.lTensor_tmul,LinearMap.mul'_apply]

theorem wrap₃ (e a b c : B) :
    lastFace k B 2 (e ⊗ₜ[k] (a ⊗ₜ[k] (b ⊗ₜ[k] c))) = (c*e) ⊗ₜ[k] (a ⊗ₜ[k] b) := by
  change (merge k B (B ⊗[k] B)) (peel k B 2 (e ⊗ₜ[k] (a ⊗ₜ[k] (b ⊗ₜ[k] c)))) = _
  rw [rot₃_apply,merge_apply]

theorem ext₃ {X : Type*} [AddCommGroup X] [Module k X]
    {f g : Payload k B 3 →ₗ[k] X}
    (h : ∀ e a b c : B, f (e ⊗ₜ[k] (a ⊗ₜ[k] (b ⊗ₜ[k] c))) = g (e ⊗ₜ[k] (a ⊗ₜ[k] (b ⊗ₜ[k] c)))) : f = g := by
  change (B ⊗[k] (B ⊗[k] (B ⊗[k] B))) →ₗ[k] X at f g
  apply LinearMap.ext
  intro q
  induction q using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul e q =>
    induction q using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,TensorProduct.tmul_add,hx,hy]
    | tmul a q =>
      induction q using TensorProduct.inductionOn with
      | add x y hx hy => simp only [map_add,TensorProduct.tmul_add,hx,hy]
      | tmul b c =>
        exact h e a b c

theorem faces₃ : b₃ k B =
    face k B 2 0 - face k B 2 1 + face k B 2 2 - lastFace k B 2 := by
  apply ext₃
  intro e a b c
  rw [b₃_apply,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.sub_apply]
  erw [slot₃_0,slot₃_1,slot₃_2,wrap₃]

theorem rot₄_apply (e a b c d : B) :
    peel k B 3 (e ⊗ₜ[k] (a ⊗ₜ[k] (b ⊗ₜ[k] (c ⊗ₜ[k] d)))) = d ⊗ₜ[k] (e ⊗ₜ[k] (a ⊗ₜ[k] (b ⊗ₜ[k] c))) := by
  have h := LinearEquiv.apply_symm_apply (peel k B 3) (d ⊗ₜ[k] (e ⊗ₜ[k] (a ⊗ₜ[k] (b ⊗ₜ[k] c))))
  change peel k B 3 (sealedEnd k 3 (e ⊗ₜ[k] (a ⊗ₜ[k] (b ⊗ₜ[k] c))) d) = _ at h
  rw [seal_next,seal_next,seal_next,seal_zero] at h
  exact h

theorem slot₄_0 (e a b c d : B) :
    face k B 3 0 (e ⊗ₜ[k] (a ⊗ₜ[k] (b ⊗ₜ[k] (c ⊗ₜ[k] d)))) = (e*a) ⊗ₜ[k] (b ⊗ₜ[k] (c ⊗ₜ[k] d)) := by
  change (merge k B (B ⊗[k] (B ⊗[k] B))) (e ⊗ₜ[k] (a ⊗ₜ[k] (b ⊗ₜ[k] (c ⊗ₜ[k] d)))) = _
  rw [merge_apply]

theorem slot₄_1 (e a b c d : B) :
    face k B 3 1 (e ⊗ₜ[k] (a ⊗ₜ[k] (b ⊗ₜ[k] (c ⊗ₜ[k] d)))) = e ⊗ₜ[k] ((a*b) ⊗ₜ[k] (c ⊗ₜ[k] d)) := by
  change ((merge k B (B ⊗[k] B)).lTensor B) (e ⊗ₜ[k] (a ⊗ₜ[k] (b ⊗ₜ[k] (c ⊗ₜ[k] d)))) = _
  rw [LinearMap.lTensor_tmul,merge_apply]

theorem slot₄_2 (e a b c d : B) :
    face k B 3 2 (e ⊗ₜ[k] (a ⊗ₜ[k] (b ⊗ₜ[k] (c ⊗ₜ[k] d)))) = e ⊗ₜ[k] (a ⊗ₜ[k] ((b*c) ⊗ₜ[k] d)) := by
  change (((merge k B (B)).lTensor B).lTensor B) (e ⊗ₜ[k] (a ⊗ₜ[k] (b ⊗ₜ[k] (c ⊗ₜ[k] d)))) = _
  rw [LinearMap.lTensor_tmul,LinearMap.lTensor_tmul,merge_apply]

theorem slot₄_3 (e a b c d : B) :
    face k B 3 3 (e ⊗ₜ[k] (a ⊗ₜ[k] (b ⊗ₜ[k] (c ⊗ₜ[k] d)))) = e ⊗ₜ[k] (a ⊗ₜ[k] (b ⊗ₜ[k] (c*d))) := by
  change ((((LinearMap.mul' k B).lTensor B).lTensor B).lTensor B) (e ⊗ₜ[k] (a ⊗ₜ[k] (b ⊗ₜ[k] (c ⊗ₜ[k] d)))) = _
  rw [LinearMap.lTensor_tmul,LinearMap.lTensor_tmul,LinearMap.lTensor_tmul,LinearMap.mul'_apply]

theorem wrap₄ (e a b c d : B) :
    lastFace k B 3 (e ⊗ₜ[k] (a ⊗ₜ[k] (b ⊗ₜ[k] (c ⊗ₜ[k] d)))) = (d*e) ⊗ₜ[k] (a ⊗ₜ[k] (b ⊗ₜ[k] c)) := by
  change (merge k B (B ⊗[k] (B ⊗[k] B))) (peel k B 3 (e ⊗ₜ[k] (a ⊗ₜ[k] (b ⊗ₜ[k] (c ⊗ₜ[k] d))))) = _
  rw [rot₄_apply,merge_apply]

theorem ext₄ {X : Type*} [AddCommGroup X] [Module k X]
    {f g : Payload k B 4 →ₗ[k] X}
    (h : ∀ e a b c d : B, f (e ⊗ₜ[k] (a ⊗ₜ[k] (b ⊗ₜ[k] (c ⊗ₜ[k] d)))) = g (e ⊗ₜ[k] (a ⊗ₜ[k] (b ⊗ₜ[k] (c ⊗ₜ[k] d))))) : f = g := by
  change (B ⊗[k] (B ⊗[k] (B ⊗[k] (B ⊗[k] B)))) →ₗ[k] X at f g
  apply LinearMap.ext
  intro q
  induction q using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul e q =>
    induction q using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,TensorProduct.tmul_add,hx,hy]
    | tmul a q =>
      induction q using TensorProduct.inductionOn with
      | add x y hx hy => simp only [map_add,TensorProduct.tmul_add,hx,hy]
      | tmul b q =>
        induction q using TensorProduct.inductionOn with
        | add x y hx hy => simp only [map_add,TensorProduct.tmul_add,hx,hy]
        | tmul c d =>
          exact h e a b c d

theorem faces₄ : b₄ k B =
    face k B 3 0 - face k B 3 1 + face k B 3 2 - face k B 3 3 + lastFace k B 3 := by
  apply ext₄
  intro e a b c d
  rw [b₄_apply,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.sub_apply]
  erw [slot₄_0,slot₄_1,slot₄_2,slot₄_3,wrap₄]

end LeanK6.PeriodMaps.Unpack

