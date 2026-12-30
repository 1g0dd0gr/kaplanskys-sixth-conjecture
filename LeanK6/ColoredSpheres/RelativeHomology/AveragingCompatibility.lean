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

public import LeanK6.ColoredSpheres.RelativeHomology.Faces

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-! Haar-compatible Hochschild boundaries on tensor chains. -/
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

variable (E : Integral k J) [FiniteDimensional k J] [CharZero k]
variable (hs : Function.Involutive (antipode k (A:=J))) (hm : MultActionCompat τ)

include hs hm in
theorem average₃ :
    (tensorAct τ 2 E.e).comp (b₃ k B) = (b₃ k B).comp (tensorAct τ 3 E.e) := by
  rw [faces₃]
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.add_apply,map_sub,map_add]
  erw [face_equiv τ hm 2 0 E.e x,face_equiv τ hm 2 1 E.e x,face_equiv τ hm 2 2 E.e x,
    last_average τ E hs hm 2 x]
  rfl

include hs hm in
theorem average₄ :
    (tensorAct τ 3 E.e).comp (b₄ k B) = (b₄ k B).comp (tensorAct τ 4 E.e) := by
  rw [faces₄]
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply,LinearMap.add_apply,LinearMap.sub_apply,map_sub,map_add]
  erw [face_equiv τ hm 3 0 E.e x,face_equiv τ hm 3 1 E.e x,face_equiv τ hm 3 2 E.e x,
    face_equiv τ hm 3 3 E.e x,last_average τ E hs hm 3 x]
  rfl

omit [FiniteDimensional k J] [CharZero k] in
theorem central_average (e a b c : B) (ha : a ∈ invSpace τ)
    (hb : b ∈ invSpace τ) (hc : c ∈ invSpace τ) :
    tensorAct τ 3 E.e (e ⊗ₜ[k] (a ⊗ₜ[k] (b ⊗ₜ[k] c))) =
      τ E.e e ⊗ₜ[k] (a ⊗ₜ[k] (b ⊗ₜ[k] c)) :=
  pair_fixed_right τ (pair τ (pair τ τ)) E.e e
    (tensor_inv τ (pair τ τ) ha (tensor_inv τ τ hb hc))

omit [FiniteDimensional k J] [CharZero k] in
theorem central_killed (R : Type v) [CommRing R] [Algebra k R] [Algebra R B] [IsScalarTower k R B]
    (hR : ∀ r : R, algebraMap R B r ∈ invSpace τ)
    (ξ : Dual k (Payload k B 3)) (hξ : ξ.comp (tensorAct τ 3 E.e) = ξ)
    (hi : ∀ e a b c : B, e ∈ invSpace τ → a ∈ invSpace τ → b ∈ invSpace τ → c ∈ invSpace τ →
      ξ (e ⊗ₜ[k] (a ⊗ₜ[k] (b ⊗ₜ[k] c))) = 0) :
    centralTensors k B R ≤ ker ξ := by
  apply Submodule.span_le.mpr
  rintro _ ⟨e,a,b,c,rfl⟩
  rw [SetLike.mem_coe,mem_ker]
  conv_lhs => rw [← hξ]
  change ξ (tensorAct τ 3 E.e _) = 0
  rw [central_average τ E _ _ _ _ (hR a) (hR b) (hR c)]
  exact hi _ _ _ _ (average_mem E τ e) (hR a) (hR b) (hR c)

end LeanK6.PeriodMaps.Unpack

