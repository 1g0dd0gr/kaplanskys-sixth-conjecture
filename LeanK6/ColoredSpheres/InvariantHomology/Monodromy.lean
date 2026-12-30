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

public import LeanK6.ColoredSpheres.InvariantHomology.Etale

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 5100
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

namespace Divisibility.InvariantHomology
open Module Coalgebra HopfAlgebra TensorProduct
open LeanK6.ColoredSpheres LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators
open LeanK6.PeriodMaps.InvariantIntegral LeanK6.TraceBounds.Diagonal LeanK6.TraceBounds.AntipodeTrace
open LeanK6.ColoredSpheres.Braid.Tails
variable {k J : Type*} [Field k] [Ring J] [HopfAlgebra k J]

namespace RightAction
variable {A U V : Type*} [Ring A] [Algebra k A] [AddCommGroup U] [Module k U]
  [AddCommGroup V] [Module k V]
  {ρ : J →ₐ[k] Module.End k A} {α : J →ₐ[k] Module.End k U} {β : J →ₐ[k] Module.End k V}
  {T : Crossing k J}

variable (M : RightAction ρ α)

/-- Locality is invariance of the right action under the two braidings. -/
def Local (T : Crossing k J) : Prop :=
  ∀ z, TensorProduct.lift M.act (T.fullTurn α ρ z) = TensorProduct.lift M.act z

theorem local_iff : M.Local T ↔
    ∀ u a, ∑ i, ∑ j, M.act (α (T.r i * T.l j) u) (ρ (T.l i * T.r j) a) = M.act u a := by
  have h (u : U) (a : A) :
      TensorProduct.lift M.act (T.fullTurn α ρ (u ⊗ₜ[k] a)) =
        ∑ i, ∑ j, M.act (α (T.r i * T.l j) u) (ρ (T.l i * T.r j) a) := by
    simp only [T.fullTurn_eq,T.monodromy_sum,map_sum,LinearMap.sum_apply,
      pairAction_tmul,TensorProduct.lift.tmul]
  constructor
  · intro hM u a
    rw [← h,hM _,TensorProduct.lift.tmul]
  · intro hM z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
    | tmul u a => rw [h,hM,TensorProduct.lift.tmul]

/-- Linear evaluation of the two outside actions on a right module. -/
def evaluate : J ⊗[k] A →ₗ[k] Module.End k U :=
  TensorProduct.lift (LinearMap.mk₂ k
    (fun g a => (M.act.flip a).comp (α g))
    (by intros; ext; simp only [map_add,LinearMap.comp_apply,LinearMap.add_apply])
    (by intros; ext; simp only [map_smul,LinearMap.comp_apply,LinearMap.smul_apply])
    (by intros; ext; simp only [map_add,LinearMap.comp_apply,LinearMap.add_apply])
    (by intros; ext; simp only [map_smul,LinearMap.comp_apply,LinearMap.smul_apply]))

theorem evaluate_tmul (g : J) (a : A) (u : U) :
    M.evaluate (g ⊗ₜ[k] a) u = M.act (α g u) a := rfl

theorem evaluate_one : M.evaluate 1 = 1 := by
  ext x
  rw [Algebra.TensorProduct.one_def,evaluate_tmul,map_one α,one_apply_eq_self,M.unit]

theorem evaluate_frame (h : M.Local T) (x y : A) (g : J) (b : A) (z : U) :
    M.evaluate (Channel.frame ρ T x y * (g ⊗ₜ[k] b)) z =
      M.act (M.act (α g z) (x*y)) b := by
  rw [Channel.frame]
  simp only [Finset.sum_mul,Algebra.TensorProduct.tmul_mul_tmul,map_sum,LinearMap.sum_apply,
    evaluate_tmul,map_mul,mul_apply_eq_comp]
  have H := M.local_iff.mp h (α g z) x
  simp only [map_mul,mul_apply_eq_comp] at H
  have e := congrArg ((M.act.flip b).comp (M.act.flip y)) H
  simp only [map_sum,LinearMap.comp_apply,LinearMap.flip_apply] at e
  simpa only [← M.assoc] using e

theorem evaluate_frames {ι : Type*} [Fintype ι] (h : M.Local T) (x y : ι → A)
    (he : ∑ i, x i * y i = 1) (w : J ⊗[k] A) :
    M.evaluate ((∑ i, Channel.frame ρ T (x i) (y i)) * w) = M.evaluate w := by
  induction w using TensorProduct.inductionOn with
  | add u v hu hv => rw [mul_add,map_add,map_add,hu,hv]
  | tmul g b =>
    ext z
    simp only [Finset.sum_mul,map_sum,LinearMap.sum_apply,M.evaluate_frame h,evaluate_tmul]
    change ∑ i, M.act.flip b (M.act (α g z) (x i * y i)) = _
    rw [← map_sum,← map_sum,he,M.unit]
    rfl

theorem evaluate_test (h : J) (x y : A) (z : U) :
    M.evaluate (Channel.test ρ h x y) z = M.act (α h (M.act z x)) y := by
  rw [Channel.test,M.compat]
  simp only [map_sum,LinearMap.sum_apply,evaluate_tmul,M.assoc]

end RightAction
end Divisibility.InvariantHomology
