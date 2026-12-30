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

public import LeanK6.ColoredSpheres.RelativeHomology.Rotate
public import LeanK6.ColoredSpheres.BarComplex.InvolutiveAction

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-!
Multiplication in the two Hochschild differentials uses equivariance on adjacent faces
and Haar compatibility on the cyclic face.
-/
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

theorem product_equiv (hm : MultActionCompat τ) :
    Equivariant (pair τ τ) τ (LinearMap.mul' k B) := by
  intro g x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x y =>
    rw [pair_apply _ _ (ℛ k g),map_sum,LinearMap.mul'_apply,hm]
    simp only [LinearMap.mul'_apply]

theorem merge_equiv (hm : MultActionCompat τ) {X : Type*} [AddCommGroup X] [Module k X]
    (b : J →ₐ[k] Module.End k X) :
    Equivariant (pair τ (pair τ b)) (pair τ b) (merge k B X) := by
  intro g x
  let a := TensorProduct.assoc k B B X
  have ha := equiv_symm (pair (pair τ τ) b) (pair τ (pair τ b)) a (reassoc τ τ b) g x
  have hl := lift_left _ _ b _ (product_equiv τ hm) g (a.symm x)
  exact (congrArg ((LinearMap.mul' k B).rTensor X) ha).trans hl

variable (k B)
/-- Adjacent face. The index is saturated at n. -/
def face : ∀ n : ℕ, ℕ → Payload k B (n+1) →ₗ[k] Payload k B n
  | 0, _ => LinearMap.mul' k B
  | n+1, 0 => merge k B (Payload k B n)
  | n+1, i+1 => (face n i).lTensor B

/-- The cyclic face multiplies by the last factor on the left. -/
def lastFace (n : ℕ) : Payload k B (n+1) →ₗ[k] Payload k B n :=
  (face k B n 0).comp (peel k B n).toLinearMap

variable {k B}

theorem face_equiv (hm : MultActionCompat τ) (n i : ℕ) :
    Equivariant (tensorAct τ (n+1)) (tensorAct τ n) (face k B n i) := by
  induction n generalizing i with
  | zero => rw [face]; exact product_equiv τ hm
  | succ n ih =>
    cases i with
    | zero => rw [face]; exact merge_equiv τ hm (tensorAct τ n)
    | succ i => rw [face]; exact lift_right _ _ τ _ (ih i)

variable (E : Integral k J) [FiniteDimensional k J] [CharZero k]
variable (hs : Function.Involutive (antipode k (A:=J)))

include hs in
theorem last_average (hm : MultActionCompat τ) (n : ℕ) (x : Payload k B (n+1)) :
    lastFace k B n (tensorAct τ (n+1) E.e x) = tensorAct τ n E.e (lastFace k B n x) := by
  change face k B n 0 (peel k B n (tensorAct τ (n+1) E.e x)) = _
  rw [peel_average τ E hs]
  exact face_equiv τ hm n 0 E.e _

end LeanK6.PeriodMaps.Unpack

