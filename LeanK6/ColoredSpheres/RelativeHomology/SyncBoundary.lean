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

/-! The simultaneous color operation commutes with positive-degree
Hochschild boundaries, including the enveloping tensor balance. -/
noncomputable section
open Module TensorProduct LinearMap
namespace LeanK6.PeriodMaps.Unpack
open LeanK6.ColoredSpheres.Bar
open scoped LeanK6.ColoredSpheres.Bar
set_option maxHeartbeats 150000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 5000
universe u v
variable {k : Type u} {B : Type v} [Field k] [Ring B] [Algebra k B]
variable (f : B →ₐ[k] B)

theorem applyAll_L (n : ℕ) (a : B) (z : Payload k B (n+1)) :
    applyAll f (n+1) ((term k B (n+1)).L a z) =
      (term k B (n+1)).L (f a) (applyAll f (n+1) z) := by
  change B ⊗[k] Payload k B n at z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x y =>
    rw [term_left n a x y, applyAll_step f n (a*x) y,applyAll_step f n x y,
      term_left n (f a) (f x) (applyAll f n y),map_mul f]

theorem raw_applyAll (n : ℕ) (z : Payload k B (n+1)) :
    raw k B n (applyAll f (n+1) z) = applyAll f n (raw k B n z) := by
  induction n with
  | zero =>
    change B ⊗[k] B at z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul x y =>
      rw [applyAll_step f 0 x y,raw_zero (f x) (applyAll f 0 y),raw_zero x y]
      exact (map_mul f x y).symm
  | succ n ih =>
    change B ⊗[k] Payload k B (n+1) at z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul a x =>
      rw [applyAll_step f (n+1) a x, raw_succ n (f a) (applyAll f (n+1) x),
        raw_succ n a x,map_sub,applyAll_L f n a x,applyAll_step f n a (raw k B n x),ih]

theorem synchronized_boundary (n : ℕ) (z : Chains k B (n+2)) :
    tens k B (differential k B (n+2)) (synchronized f (n+1) z) =
      synchronized f n (tens k B (differential k B (n+2)) z) := by
  obtain ⟨z,rfl⟩ := (bal k _ _ _).mkQ_surjective z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul u w =>
    rw [synchronized_pure,tens_pure,tens_pure,synchronized_pure]
    exact congrArg (fun t : Word k B (n+2) =>
      (bal k _ _ _).mkQ (f u ⊗ₜ[k] t)) (raw_applyAll f (n+2) w)

end LeanK6.PeriodMaps.Unpack

