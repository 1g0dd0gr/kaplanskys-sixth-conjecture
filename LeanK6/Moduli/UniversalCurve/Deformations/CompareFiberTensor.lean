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

public import LeanK6.Moduli.UniversalCurve.Deformations.CompareFiberRing
public import LeanK6.Moduli.UniversalCurve.Deformations.CompareFiberFields
public import Mathlib.AlgebraicGeometry.Morphisms.IsIso

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 175000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootRatios.CompareFiber
open scoped Classical
universe u

open scoped TensorProduct
variable {R B D : Type u} [CommRing R] [CommRing B] [CommRing D]

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CommRingCat

variable [Algebra R B] [Algebra B D] [Algebra R D] [IsScalarTower R B D]

theorem tensor_bijective
    (h : Fields (Spec.map (ofHom (algebraMap R B))) (Spec.map (ofHom (algebraMap B D))))
    (K : Type u) [Field K] [Algebra R K] : Function.Bijective (tensorMap R B D K) := by
  let p := Spec.map (ofHom (algebraMap R D))
  let q := Spec.map (ofHom (algebraMap R B))
  let f := Spec.map (ofHom (algebraMap B D))
  let t := Spec.map (ofHom (algebraMap R K))
  have e : f ≫ q = p := by
    unfold f q p
    rw [← Spec.map_comp,← ofHom_comp,← IsScalarTower.algebraMap_eq R B D]
  let g := Spec.map (ofHom (tensorMap R B D K).toRingHom)
  have x := (isPullback_SpecMap_of_isPushout _ _ _ _ (isPushout_tensorProduct R K D)).flip
  have y := (isPullback_SpecMap_of_isPushout _ _ _ _ (isPushout_tensorProduct R K B)).flip
  have a : IsIso g := by
    refine (square_iff p q f e t x y g ?_ ?_).mpr (h K t)
    · unfold g f
      rw [← Spec.map_comp,← Spec.map_comp]
      rfl
    · unfold g
      rw [← Spec.map_comp]
      congr 1
      ext b
      change b ⊗ₜ[R] (algebraMap B D) 1 = b ⊗ₜ[R] (1 : D)
      rw [map_one]
  exact (isIso_SpecMap_iff (f:=ofHom (tensorMap R B D K).toRingHom)).mp a

theorem iso_spec_of_fields [Module.Finite B D] [Module.Flat R D]
    [Algebra.FinitePresentation R B] [Algebra.FinitePresentation R D]
    (h : Fields (Spec.map (ofHom (algebraMap R B))) (Spec.map (ofHom (algebraMap B D)))) :
    IsIso (Spec.map (ofHom (algebraMap B D))) :=
  isIso_SpecMap_iff.mpr (bijective_of_fields (R:=R) (B:=B) (D:=D) (tensor_bijective h))

end LeanK6.Divisibility.RootRatios.CompareFiber
end
