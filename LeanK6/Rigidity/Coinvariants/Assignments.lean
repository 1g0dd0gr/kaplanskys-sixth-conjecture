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

public import LeanK6.Rigidity.Coinvariants.Degrees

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

variable [Fintype ι] {m : ℕ} {β : Fin (m+1) → ι → ℕ} {i : (pieces C T m).index}
    (h : contents C T m i = β)

abbrev Block (m : ℕ) (β : Fin (m+1) → ι → ℕ) := (graded C T m β).Hom

def assignment : Block C T m β ≃ₗ[ℂ] (product C T m i).Hom :=
  Degree.identify (by rw [← h,graded_eq])

def q : homUnit ((multiAction C T m).src i) →ₗ[ℂ] Block C T m β :=
  (assignment C T h).symm.toLinearMap.comp (pHom C T m i)

variable [IsSemisimpleRing J]

theorem q_surjective : Function.Surjective (q C T h) :=
  (assignment C T h).symm.surjective.comp (onto_hom C T m i)

def realize : Block C T m β ≃ₗ[ℂ] LinearMap.range (quotientMap C T m i) :=
  (assignment C T h).trans (overImage C T m i)

theorem value (v : Block C T m β) :
    (realize C T h v).val = (graded C T m β).read v :=
  Degree.identified (P:=graded C T m β) (Q:=product C T m i) (by rw [← h,graded_eq]) v

theorem reads_quotient (v : homUnit ((multiAction C T m).src i)) :
    realize C T h (q C T h v) = (quotientMap C T m i).rangeRestrict (fromUnit _ v) := by
  change overImage C T m i (assignment C T h ((assignment C T h).symm (pHom C T m i v))) = _
  rw [LinearEquiv.apply_symm_apply,quotient_value]

end LeanK6.Divisibility.Coinvariants
end
