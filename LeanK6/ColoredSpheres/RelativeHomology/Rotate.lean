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

public import LeanK6.ColoredSpheres.RelativeHomology.High
public import LeanK6.ColoredSpheres.RelativeHomology.NormalizedAveraging

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-!
Cyclic permutation of any number of tensor factors commutes with Haar averaging even
when the permutation is not J-linear.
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

def tensorAct : ∀ n : ℕ, J →ₐ[k] Module.End k (Payload k B n)
  | 0 => τ
  | n+1 => pair τ (tensorAct n)

def gather (k : Type u) (B : Type v) [Field k] [Ring B] [Algebra k B] :
    ∀ n : ℕ, Payload k B (n+1) ≃ₗ[k] Payload k B n ⊗[k] B
  | 0 => LinearEquiv.refl k (B ⊗[k] B)
  | n+1 => ((gather k B n).lTensor B).trans (TensorProduct.assoc k B (Payload k B n) B).symm

theorem gather_sealed (n : ℕ) (x : Payload k B n) (y : B) :
    gather k B n (sealedEnd k n x y) = x ⊗ₜ[k] y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change B ⊗[k] Payload k B n at x
    induction x using TensorProduct.inductionOn with
    | add x z hx hz =>
      simp only [sealedEnd,tmul_add,add_tmul,map_add] at *
      rw [hx,hz]
    | tmul a x =>
      rw [seal_next,gather,LinearEquiv.trans_apply,LinearEquiv.lTensor_tmul,ih,
        TensorProduct.assoc_symm_tmul]

theorem peel_gather (n : ℕ) (x : Payload k B (n+1)) :
    peel k B n x = TensorProduct.comm k (Payload k B n) B (gather k B n x) := by
  obtain ⟨x,rfl⟩ := (peel k B n).symm.surjective x
  induction x using TensorProduct.inductionOn with
  | add x z hx hz => simp only [map_add,hx,hz]
  | tmul y x =>
    change peel k B n ((peel k B n).symm (y ⊗ₜ[k] x)) =
      TensorProduct.comm k (Payload k B n) B (gather k B n (sealedEnd k n x y))
    rw [LinearEquiv.apply_symm_apply,gather_sealed,TensorProduct.comm_tmul]

theorem gather_equiv (n : ℕ) :
    Equivariant (tensorAct τ (n+1)) (pair (tensorAct τ n) τ) (gather k B n).toLinearMap := by
  induction n with
  | zero => intro g x; rfl
  | succ n ih =>
    intro g x
    let f := (gather k B n).toLinearMap.lTensor B
    let a := TensorProduct.assoc k B (Payload k B n) B
    have hl := lift_right _ _ τ _ ih g x
    have ha := equiv_symm (pair (pair τ (tensorAct τ n)) τ) (pair τ (pair (tensorAct τ n) τ)) a (reassoc τ (tensorAct τ n) τ) g (f x)
    exact (congrArg a.symm hl).trans ha

variable (E : Integral k J) [FiniteDimensional k J] [CharZero k]
variable (hs : Function.Involutive (antipode k (A:=J)))

include hs in
theorem peel_average (n : ℕ) (x : Payload k B (n+1)) :
    peel k B n (tensorAct τ (n+1) E.e x) = tensorAct τ (n+1) E.e (peel k B n x) := by
  rw [peel_gather,peel_gather]
  have hg := gather_equiv τ n E.e x
  rw [LinearEquiv.coe_coe] at hg
  rw [hg,cyclic E (tensorAct τ n) τ hs]
  rfl

end LeanK6.PeriodMaps.Unpack

