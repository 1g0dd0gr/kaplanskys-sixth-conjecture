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

public import LeanK6.Rigidity.Pentagon.Multiply

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 190000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 7800
set_option synthInstance.maxHeartbeats 190000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.Divisibility.Orbifold

namespace LeanK6.Divisibility.RootForms.Refinement
open LeanK6.PeriodMaps.Family
open Module InvariantIntegral FourFaces Canonical Cochain Pentagon
open LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators LeanK6.ColoredSpheres.Bar
open LeanK6.Statements.Boundary LeanK6.TraceBounds.AntipodeTrace Unpack
open DiskBraids DiskBraids.Cable BoundaryRigidity
open scoped unitInterval TensorProduct CategoryTheory.Prod


variable {J : Type*} [Ring J] [HopfAlgebra ℂ J]
    {ι : Type} [DecidableEq ι] (C : ι → Label ℂ J) (T : Crossing ℂ J)
    (hs : Function.Involutive (HopfAlgebra.antipode ℂ (A := J)))
    (hC : ∀ t, (C t).act T.curl = 1)
    (i : (pieces C T 4).index) (b : Fin 5)
    [Fintype ι] [IsSemisimpleRing J]
local notation "M₃" => RibbonOperators.merge C T i
local notation "W" => invSpace (Action.src (multiAction C T 4) i)
local notation "q₅" => quotientMap C T 4 i
local notation "q₄" => quotientMap C T 3 (M₃ b)

theorem by_quotient (P : Dual ℂ (LinearMap.range (q₄))) (Q : Dual ℂ (LinearMap.range (q₅)))
    (z : degreeBlock C T 4 i)
    (hev : ∀ w : W, P ((q₄).rangeRestrict (RibbonOperators.glue C T i b w)) = Q ((q₅).rangeRestrict w)) :
    P (imageOf C T 3 (M₃ b) (multiply C T hs hC i b z)) =
      Q (imageOf C T 4 i z) := by
  obtain ⟨w,rfl⟩ := Coinvariants.q_surjective C T (m := 4) (i := i) rfl z
  have e := multiply_q C T hs hC i b w
  unfold toDegree imageOf at e
  unfold imageOf
  rw [e,Coinvariants.reads_quotient]
  exact hev _

theorem from_quotient (P : Dual ℂ (LinearMap.range (q₄))) (Q : Dual ℂ (LinearMap.range (q₅)))
    (w : W)
    (hev : ∀ z : degreeBlock C T 4 i,
      P (imageOf C T 3 (M₃ b) (multiply C T hs hC i b z)) = Q (imageOf C T 4 i z)) :
    P ((q₄).rangeRestrict (RibbonOperators.glue C T i b w)) = Q ((q₅).rangeRestrict w) := by
  let e := Coinvariants.fromUnit ((multiAction C T 4).src i)
  have h := hev (toDegree C T 4 i (e.symm w))
  rw [multiply_q] at h
  unfold toDegree imageOf at h
  rw [Coinvariants.reads_quotient] at h
  change P ((q₄).rangeRestrict (RibbonOperators.glue C T i b (e (e.symm w)))) =
    Q ((q₅).rangeRestrict (e (e.symm w))) at h
  rwa [LinearEquiv.apply_symm_apply] at h

end LeanK6.Divisibility.RootForms.Refinement
end
