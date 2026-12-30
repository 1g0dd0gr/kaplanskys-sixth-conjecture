/-
Copyright (c) 2026 1goddogr. All rights reserved.
Released under the Apache License, Version 2.0.
SPDX-License-Identifier: Apache-2.0
Authors: 1goddogr

Source: 1goddogr, "Kaplansky's sixth conjecture",
Hexagon 2612.01429v1 (December 12, 2026).
https://hexagonmath.org/2612.01429v1
-/
/-
Split any epimorphism of equivariant right C-modules, including the augmentation.
-/
module

public import LeanK6.ColoredSpheres.InvariantHomology.BlockAverage
public import Mathlib.RingTheory.SimpleModule.InjectiveProjective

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
variable {C U V : Type*} [Ring C] [Algebra k C] [AddCommGroup U] [Module k U]
  [AddCommGroup V] [Module k V]
  {σ : J →ₐ[k] Module.End k C} {α : J →ₐ[k] Module.End k U} {β : J →ₐ[k] Module.End k V}


variable [IsSemisimpleRing J]

/-- A surjective equivariant map has a J-linear section. -/
theorem section_exists (f : U →ₗ[k] V) (onto : Function.Surjective f)
    (fe : Equivariant α β f) :
    ∃ r : V →ₗ[k] U, (∀ y, f (r y) = y) ∧ Equivariant β α r := by
  let : Module J U := Module.compHom U α.toRingHom
  let : Module J V := Module.compHom V β.toRingHom
  let fJ : U →ₗ[J] V := { f with map_smul' := fe }
  have : Module.Projective J V := Module.projective_of_isSemisimpleRing J V
  obtain ⟨r,hr⟩ := fJ.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  refine ⟨{ r with map_smul' := ?_ },fun y => LinearMap.congr_fun hr y,fun h x => r.map_smul h x⟩
  intro c x
  have hc (y : V) : c • y = algebraMap k J c • y := by
    change c • y = β _ y
    rw [AlgHom.commutes]; rfl
  have hc' (y : U) : c • y = algebraMap k J c • y := by
    change c • y = α _ y
    rw [AlgHom.commutes]; rfl
  change r (c • x) = c • r x
  rw [hc,hc',map_smul]

/-- Average a J-linear section of f against the invariant separability
element of C. This yields a simultaneous J-linear and right C-linear section. -/
theorem split_epi [CharZero k] [IsAlgClosed k] [IsSemisimpleRing C] [Module.Finite k C]
    (M : RightAction σ α) (N : RightAction σ β)
    (hm : MultActionCompat σ) (hu : ∀ h, σ h 1 = counit (R:=k) h • 1)
    (hs : Function.Involutive (antipode k (A:=J)))
    (f : U →ₗ[k] V) (onto : Function.Surjective f) (fe : Equivariant α β f)
    (fr : ∀ x c, f (M.act x c) = N.act (f x) c) :
    ∃ t : V →ₗ[k] U, (∀ y, f (t y) = y) ∧ (∀ y c, t (N.act y c) = M.act (t y) c) ∧
      Equivariant β α t := by
  obtain ⟨r,hr,he⟩ := section_exists f onto fe
  obtain ⟨s,h⟩ := MatrixBlocks.split σ hm hs
  have h₁ (g : J) : (∑ i ∈ (ℛ k g).index, TensorProduct.map (σ ((ℛ k g).left i))
      (σ ((ℛ k g).right i)) (s.sec 1)) = counit (R:=k) g • s.sec 1 := by
    rw [← h,hu,map_smul]
  let μ : V ⊗[k] C →ₗ[k] U := (TensorProduct.lift M.act).comp (r.rTensor C)
  have hμ (y : V) (c : C) : μ (y ⊗ₜ[k] c) = M.act (r y) c := by
    simp only [μ,LinearMap.comp_apply,LinearMap.rTensor_tmul,TensorProduct.lift.tmul]
  refine ⟨μ.comp (N.expand (s.sec 1)),?_,?_,?_⟩
  · have e : f.comp μ = TensorProduct.lift N.act := by
      apply TensorProduct.ext'
      intro y c
      rw [LinearMap.comp_apply,hμ,fr,hr,TensorProduct.lift.tmul]
    intro y
    exact (LinearMap.congr_fun e _).trans (N.expand_mul s y)
  · intro y c
    have e (z : V ⊗[k] C) :
        μ ((LinearMap.mulRight k c).lTensor V z) = M.act (μ z) c := by
      induction z using TensorProduct.inductionOn with
      | add a b ha hb => simp only [map_add,LinearMap.add_apply,ha,hb]
      | tmul a b => rw [LinearMap.lTensor_tmul,LinearMap.mulRight_apply,hμ,hμ,M.assoc]
    rw [LinearMap.comp_apply,N.expand_right,e]
    rfl
  · intro g y
    rw [LinearMap.comp_apply,N.expand_equivariant s h₁,map_sum,LinearMap.comp_apply]
    induction N.expand (s.sec 1) y using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add,Finset.sum_add_distrib,ha,hb]
    | tmul y c =>
      rw [hμ,M.compat]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [TensorProduct.map_tmul,hμ,he]

end RightAction
end Divisibility.InvariantHomology
