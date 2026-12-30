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

public import LeanK6.Moduli.UniversalCurve.Deformations.CompareFiberModules
public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.TensorProduct.Maps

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

variable [Algebra R B] [Algebra B D] [Algebra R D] [IsScalarTower R B D]

abbrev tensorMap (R B D K : Type u) [CommRing R] [CommRing B] [CommRing D]
    [CommRing K] [Algebra R B] [Algebra B D] [Algebra R D] [IsScalarTower R B D] [Algebra R K] :
    K ⊗[R] B →ₐ[R] K ⊗[R] D :=
  Algebra.TensorProduct.map (AlgHom.id R K) (IsScalarTower.toAlgHom R B D)

theorem bijective_of_fields [Module.Finite B D] [Module.Flat R D]
    [Algebra.FinitePresentation R B] [Algebra.FinitePresentation R D]
    (h : ∀ (K : Type u) [Field K] [Algebra R K], Function.Bijective (tensorMap R B D K)) :
    Function.Bijective (algebraMap B D) := by
  let f := Algebra.linearMap B D
  have s : Function.Surjective f := surjective_of_fields (R:=R) f fun K _ _ => (h K).2
  have k : (LinearMap.ker f).FG :=
    Algebra.FinitePresentation.ker_fG_of_surjective (IsScalarTower.toAlgHom R B D) s
  let : Module.Finite B (LinearMap.ker f) := Module.Finite.iff_fg.mpr k
  exact ⟨injective_of_fields (R:=R) f s fun K _ _ => (h K).1,s⟩

end LeanK6.Divisibility.RootRatios.CompareFiber
end
