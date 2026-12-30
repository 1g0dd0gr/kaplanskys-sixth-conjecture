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

public import LeanK6.ColoredSpheres.RibbonOperators.Wire

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-! # Monodromy acts trivially after contraction -/
noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
namespace LeanK6.ColoredSpheres.Braid
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

variable {k J : Type*} [Field k] [Ring J] [HopfAlgebra k J]

namespace Channel
open LeanK6.PeriodMaps.InvariantIntegral LeanK6.TraceBounds.Diagonal
variable {A : Type*} [Ring A] [Algebra k A] (ρ : J →ₐ[k] Module.End k A)
  (T : Crossing k J)
local notation "S" => antipode k (A:=J)

def probe : J ⊗[k] A →ₗ[k] Module.End k A :=
  TensorProduct.lift (LinearMap.mk₂ k
    (fun g y => (LinearMap.mulRight k y).comp (ρ g))
    (by intros; ext; simp [mul_add,add_mul])
    (by intros; ext; simp [smul_mul_assoc])
    (by intros; ext; simp [mul_add])
    (by intros; ext; simp [mul_smul_comm]))

theorem probe_apply (g : J) (y x : A) :
    probe ρ (g ⊗ₜ[k] y) x = ρ g x * y := rfl

theorem probe_one : probe ρ 1 = 1 := by
  ext x
  rw [Algebra.TensorProduct.one_def,probe_apply,map_one,one_apply_eq_self,mul_one]

theorem sum_turn (h : Braided ρ T) (x y : A) :
    ∑ i, ∑ j, ρ (T.r i * T.l j) x * ρ (T.l i * T.r j) y = x*y := by
  have H := congrArg (LinearMap.mul' k A) (T.fullTurn_eq ρ ρ (x ⊗ₜ[k] y))
  rw [T.fullTurn_apply, braided_mul ρ T h, braided_mul ρ T h] at H
  simp only [T.monodromy_sum,map_sum,LinearMap.sum_apply,pairAction_tmul,LinearMap.mul'_apply] at H
  exact H.symm

def frame (x y : A) : J ⊗[k] A :=
  ∑ i, ∑ j, (T.r i * T.l j) ⊗ₜ[k] (ρ (T.l i * T.r j) x * y)

theorem probe_frame (h : Braided ρ T) (x y : A) (g : J) (b z : A) :
    probe ρ (frame ρ T x y * (g ⊗ₜ[k] b)) z = ρ g z * (x*y) * b := by
  rw [frame]
  simp only [Finset.sum_mul,Algebra.TensorProduct.tmul_mul_tmul,map_sum,LinearMap.sum_apply,
    probe_apply,map_mul,mul_apply_eq_comp]
  have H := sum_turn ρ T h (ρ g z) x
  simp only [map_mul,mul_apply_eq_comp] at H
  simp only [← mul_assoc,← Finset.sum_mul,H]

theorem probe_sum {ι : Type*} [Fintype ι] (h : Braided ρ T) (x y : ι → A)
    (he : ∑ i, x i * y i = 1) (w : J ⊗[k] A) :
    probe ρ ((∑ i, frame ρ T (x i) (y i)) * w) = probe ρ w := by
  induction w using TensorProduct.inductionOn with
  | add u v hu hv => rw [mul_add,map_add,map_add,hu,hv]
  | tmul g b =>
    ext z
    simp only [Finset.sum_mul,map_sum,LinearMap.sum_apply,probe_frame ρ T h,probe_apply]
    rw [← Finset.sum_mul,← Finset.mul_sum,he,mul_one]

end Channel
end LeanK6.ColoredSpheres.Braid


