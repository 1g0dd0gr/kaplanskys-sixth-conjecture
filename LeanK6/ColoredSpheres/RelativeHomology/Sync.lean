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

public import LeanK6.ColoredSpheres.RelativeHomology.Pure

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-! Endomorphisms of the algebra act simultaneously on all bar entries.
This includes both enveloping entries of the bar word and the external
coefficient. The action need not be linear over the enveloping ring. -/
noncomputable section
open Module TensorProduct LinearMap
namespace LeanK6.PeriodMaps.Unpack
open LeanK6.ColoredSpheres.Bar
open scoped LeanK6.ColoredSpheres.Bar
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 5000
universe u v
variable {k : Type u} {B : Type v} [Field k] [Ring B] [Algebra k B]
variable (f : B →ₐ[k] B)

def applyAll : ∀ m : ℕ, Module.End k (Payload k B m)
  | 0 => f.toLinearMap
  | n+1 => TensorProduct.map f.toLinearMap (applyAll n)

theorem applyAll_zero (x : B) : applyAll f 0 x = f x := rfl

theorem applyAll_step (m : ℕ) (a : B) (x : Payload k B m) :
    applyAll f (m+1) (a ⊗ₜ[k] x) = f a ⊗ₜ[k] applyAll f m x := by
  rw [applyAll,TensorProduct.map_tmul]
  rfl

theorem applyAll_seal (m : ℕ) (x : Payload k B m) (d : B) :
    applyAll f (m+1) (sealedEnd k m x d) =
      sealedEnd k m (applyAll f m x) (f d) := by
  induction m with
  | zero =>
    change B at x
    rw [seal_zero,applyAll_step,applyAll_zero,seal_zero,applyAll_zero]
  | succ n ih =>
    change B ⊗[k] Payload k B n at x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy =>
      simp only [sealedEnd,tmul_add,map_add] at *
      rw [hx,hy]
    | tmul a z => rw [seal_next,applyAll_step,applyAll_step,seal_next,ih]

theorem applyAll_ended (m : ℕ) (a : B) (x : Payload k B m) (d : B) :
    applyAll f (m+2) (ended k m a x d) = ended k m (f a) (applyAll f m x) (f d) := by
  change applyAll f (m+2) (a ⊗ₜ[k] sealedEnd k m x d) =
    f a ⊗ₜ[k] sealedEnd k m (applyAll f m x) (f d)
  rw [applyAll_step,applyAll_seal]

def synchronized (m : ℕ) : Module.End k (Chains k B (m+1)) :=
  (pack k B m).toLinearMap.comp ((applyAll f (m+1)).comp (unpack k B m).toLinearMap)

theorem synchronized_pack (m : ℕ) (x : Payload k B (m+1)) :
    synchronized f m (pack k B m x) = pack k B m (applyAll f (m+1) x) := by
  change pack k B m (applyAll f (m+1) (unpack k B m ((unpack k B m).symm x))) = _
  rw [LinearEquiv.apply_symm_apply]

theorem synchronized_pure (m : ℕ) (u : B) (w : Word k B (m+2)) :
    synchronized f m ((bal k _ _ _).mkQ (u ⊗ₜ[k] w)) =
      (bal k (B ⊗[k] Bᵐᵒᵖ) B (Word k B (m+2))).mkQ (f u ⊗ₜ[k] applyAll f (m+2) w) := by
  induction w using ended_induction k m with
  | h₀ => simp
  | ha x y hx hy => simp only [map_add,tmul_add,hx,hy]
  | hp a x d =>
    change pack k B m (applyAll f (m+1) (unpack k B m
      ((bal k _ _ _).mkQ (u ⊗ₜ[k] ended k m a x d)))) = _
    apply (unpack k B m).injective
    rw [pack,LinearEquiv.apply_symm_apply,unpack_apply,applyAll_step,map_mul,map_mul,
      applyAll_ended,unpack_apply]

end LeanK6.PeriodMaps.Unpack

