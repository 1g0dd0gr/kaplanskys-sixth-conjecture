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

public import LeanK6.ColoredSpheres.RelativeHomology.Sync

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-!
In normalized coordinates the coefficient action is defined after cyclic reduction.
For central s it is given on arbitrary representatives by multiplication of the
coefficient.
-/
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
variable (s : B) (hs : ∀ a, s*a = a*s)

def multiplyCoeff (m : ℕ) : Module.End k (Chains k B (m+1)) :=
  (pack k B m).toLinearMap.comp (((LinearMap.mulLeft k s).rTensor (Payload k B m)).comp
    (unpack k B m).toLinearMap)

theorem multiplyCoeff_pack (m : ℕ) (u : B) (x : Payload k B m) :
    multiplyCoeff s m (pack k B m (u ⊗ₜ[k] x)) = pack k B m ((s*u) ⊗ₜ[k] x) := by
  change pack k B m ((LinearMap.mulLeft k s).rTensor (Payload k B m)
    (unpack k B m ((unpack k B m).symm (u ⊗ₜ[k] x)))) = _
  rw [LinearEquiv.apply_symm_apply,rTensor_tmul]
  rfl

include hs in
theorem multiplyCoeff_pure (m : ℕ) (u : B) (w : Word k B (m+2)) :
    multiplyCoeff s m ((bal k _ _ _).mkQ (u ⊗ₜ[k] w)) =
      (bal k (B ⊗[k] Bᵐᵒᵖ) B (Word k B (m+2))).mkQ ((s*u) ⊗ₜ[k] w) := by
  induction w using ended_induction k m with
  | h₀ => simp
  | ha x y hx hy => simp only [map_add,tmul_add,hx,hy]
  | hp a x d =>
    rw [reduce k m u a x d,reduce k m (s*u) a x d,
      ← pack_apply,← pack_apply,multiplyCoeff_pack,← mul_assoc s d,hs d,
      mul_assoc d s,← mul_assoc s u]

theorem synchronized_mul (m : ℕ) (z : Chains k B (m+1)) :
    synchronized f m (multiplyCoeff s m z) =
      multiplyCoeff (f s) m (synchronized f m z) := by
  obtain ⟨x,rfl⟩ := (pack k B m).surjective z
  change B ⊗[k] Payload k B m at x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul u x =>
    rw [multiplyCoeff_pack,synchronized_pack,synchronized_pack,
      applyAll_step,applyAll_step,multiplyCoeff_pack,map_mul]

theorem multiplyCoeff_product (m : ℕ) (t : B) (z : Chains k B (m+1)) :
    multiplyCoeff (s*t) m z = multiplyCoeff s m (multiplyCoeff t m z) := by
  obtain ⟨x,rfl⟩ := (pack k B m).surjective z
  change B ⊗[k] Payload k B m at x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul u x => rw [multiplyCoeff_pack,multiplyCoeff_pack,multiplyCoeff_pack,mul_assoc]

end LeanK6.PeriodMaps.Unpack

