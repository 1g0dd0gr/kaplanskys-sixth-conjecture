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

public import LeanK6.Rigidity.Coinvariants.Coefficients

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Coinvariants
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Family
open LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators LeanK6.PeriodMaps.InvariantIntegral
open LeanK6.Statements.Boundary Module LeanK6.PeriodMaps.FourFaces
open scoped TensorProduct Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 190000
variable {J : Type*} [Ring J] [HopfAlgebra ℂ J]
    {ι : Type} [DecidableEq ι] (C : ι → Label ℂ J) (T : Crossing ℂ J)

open CategoryTheory LeanK6.Divisibility.Orbifold
variable {B : Type} [Groupoid.{0} B] {V : Type} [AddCommGroup V] [Module ℂ V]
    (E : LocalSystem B) (e : ∀ x, E.fiber x ≃ₗ[ℂ] V)

variable (L : LocalSystem B) (g : ∀ x, L.fiber x ≃ₗ[ℂ] V)
    (P : E.Flat L) (h : ∀ x z, g x (P.app x z) = e x z)
include h

theorem same_transport {x y : B} (u : x ⟶ y) :
    (change E e).T u = (change L g).T u := by
  apply LinearMap.ext
  intro z
  obtain ⟨v,rfl⟩ := (e y).surjective z
  have eq : (g y).symm (e y v) = P.app y v := by rw [← h,LinearEquiv.symm_apply_apply]
  change e x (E.T u ((e y).symm (e y v))) = g x (L.T u ((g y).symm (e y v)))
  rw [LinearEquiv.symm_apply_apply,eq,← P.natural,h]

theorem same_system : change E e = change L g := by
  unfold change
  congr 1
  funext x y u
  exact same_transport E e L g P h u

end LeanK6.Divisibility.Coinvariants
end
