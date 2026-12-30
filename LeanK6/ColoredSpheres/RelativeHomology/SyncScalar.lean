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

public import LeanK6.ColoredSpheres.RelativeHomology.Multiply
public import LeanK6.ColoredSpheres.BarComplex.Global

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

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
attribute [local instance low] coeffCommutes tensModule
variable {R : Type v} [CommRing R] [Algebra k R] [Algebra R B] [IsScalarTower k R B]

theorem multiplyCoeff_smul (s : R) (m : ℕ) (z : Chains k B (m+1)) :
    multiplyCoeff (algebraMap R B s) m z = s • z := by
  obtain ⟨z,rfl⟩ := (bal k _ _ _).mkQ_surjective z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,smul_add,hx,hy]
  | tmul u w =>
    rw [multiplyCoeff_pure _ (Algebra.commutes s) m u w,← Algebra.smul_def]
    exact pair_smul k (B ⊗[k] Bᵐᵒᵖ) s u w

theorem synchronized_smul (s r : R) (h : f (algebraMap R B s) = algebraMap R B r)
    (m : ℕ) (z : Chains k B (m+1)) :
    synchronized f m (s • z) = r • synchronized f m z := by
  rw [← multiplyCoeff_smul s m z,synchronized_mul f,h,multiplyCoeff_smul]

end LeanK6.PeriodMaps.Unpack

