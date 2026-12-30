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

public import LeanK6.ColoredSpheres.RelativeHomology.SyncBoundary
public import LeanK6.ColoredSpheres.RelativeHomology.Faces

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-! Each adjacent and cyclic face separately respects simultaneous
scaling. This is stronger than compatibility with the alternating sum
and is needed for the five individual sides. -/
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
variable (f : B →ₐ[k] B)

theorem scale_face (n i : ℕ) (z : Payload k B (n+1)) :
    face k B n i (applyAll f (n+1) z) = applyAll f n (face k B n i z) := by
  induction n generalizing i with
  | zero => exact raw_applyAll f 0 z
  | succ n ih =>
    change B ⊗[k] Payload k B (n+1) at z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul x y =>
      cases i with
      | succ i =>
        rw [face,applyAll_step f (n+1) x y]
        rw [LinearMap.lTensor_tmul,LinearMap.lTensor_tmul,applyAll_step f n x (face k B n i y),ih i y]
      | zero =>
        change B ⊗[k] Payload k B n at y
        induction y using TensorProduct.inductionOn with
        | add u v hu hv => simp only [TensorProduct.tmul_add,map_add,hu,hv]
        | tmul u v =>
          rw [face,applyAll_step f (n+1) x (u ⊗ₜ[k] v),applyAll_step f n u v,
            merge_apply,merge_apply,applyAll_step f n (x*u) v,map_mul]

theorem scale_wrap4 (z : Payload k B 4) :
    lastFace k B 3 (applyAll f 4 z) = applyAll f 3 (lastFace k B 3 z) := by
  have eq : (lastFace k B 3).comp (applyAll f 4) = (applyAll f 3).comp (lastFace k B 3) := by
    apply ext₄
    intro e a b c d
    change lastFace k B 3 (applyAll f 4 (e ⊗ₜ[k] (a ⊗ₜ[k] (b ⊗ₜ[k] (c ⊗ₜ[k] d))))) =
      applyAll f 3 (lastFace k B 3 (e ⊗ₜ[k] (a ⊗ₜ[k] (b ⊗ₜ[k] (c ⊗ₜ[k] d)))))
    erw [applyAll_step,applyAll_step,applyAll_step,applyAll_step,applyAll_zero,wrap₄,wrap₄,
      applyAll_step,applyAll_step,applyAll_step,applyAll_zero,map_mul]
    rfl
  exact LinearMap.congr_fun eq z

theorem applyAll_equiv (h : Equivariant τ τ f.toLinearMap) (m : ℕ) :
    Equivariant (tensorAct τ m) (tensorAct τ m) (applyAll f m) := by
  induction m with
  | zero => exact h
  | succ m ih =>
    rw [tensorAct,applyAll]
    exact pair_map _ _ _ _ _ _ h ih

end LeanK6.PeriodMaps.Unpack

