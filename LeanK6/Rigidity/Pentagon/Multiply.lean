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

public import LeanK6.Rigidity.Coinvariants.Assignments
public import LeanK6.Rigidity.Boundary.Pentagon

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 560000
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
local notation "M₃" => RibbonOperators.merge C T i
local notation "W" => invSpace (Action.src (multiAction C T 4) i)
local notation "q₅" => quotientMap C T 4 i
local notation "q₄" => quotientMap C T 3 (M₃ b)
local notation "B" => DiskAlg C T

def faceMap (A : Type) [Ring A] [Algebra ℂ A] (b : Fin 5) :
    Payload ℂ A 4 →ₗ[ℂ] Payload ℂ A 3 :=
  if b.val = 4 then lastFace ℂ A 3 else Unpack.face ℂ A 3 b.val

include hs hC in
theorem multiply_leaves (w : W) :
    faceMap B b ((q₅) w) = (q₄) (RibbonOperators.glue C T i b w) := by
  by_cases h : b.val = 4
  · obtain rfl : b = 4 := Fin.ext h
    exact glue_last C T hs (disk_curl C T hs hC) i w
  · rw [faceMap,ite_eq_right h]
    exact glue_face C T i ⟨b.val,by omega⟩ w

def restrictedFace : LinearMap.range (q₅) →ₗ[ℂ] LinearMap.range (q₄) :=
  ((faceMap B b).comp (LinearMap.range (q₅)).subtype).codRestrict _ (by
    rintro ⟨_,w,rfl⟩
    exact ⟨RibbonOperators.glue C T i b w,(multiply_leaves C T hs hC i b w).symm⟩)

theorem restricted_value (w : W) :
    restrictedFace C T hs hC i b ((q₅).rangeRestrict w) =
      (q₄).rangeRestrict (RibbonOperators.glue C T i b w) :=
  Subtype.ext (multiply_leaves C T hs hC i b w)

variable [Fintype ι] [IsSemisimpleRing J]
open Coinvariants (contents realize)

abbrev degreeBlock (C : ι → Label ℂ J) (T : Crossing ℂ J) (m : ℕ) (k : (pieces C T m).index) :=
  Coinvariants.Block C T m (contents C T m k)

abbrev imageOf (C : ι → Label ℂ J) (T : Crossing ℂ J) (m : ℕ) (k : (pieces C T m).index) :
    degreeBlock C T m k ≃ₗ[ℂ] LinearMap.range (quotientMap C T m k) :=
  realize C T (i := k) rfl

abbrev toDegree (C : ι → Label ℂ J) (T : Crossing ℂ J) (m : ℕ) (k : (pieces C T m).index) :=
  Coinvariants.q C T (m := m) (i := k) rfl

def multiply : degreeBlock C T 4 i →ₗ[ℂ] degreeBlock C T 3 (M₃ b) :=
  (imageOf C T 3 (M₃ b)).symm.toLinearMap.comp
    ((restrictedFace C T hs hC i b).comp (imageOf C T 4 i).toLinearMap)

theorem multiply_value (z : degreeBlock C T 4 i) :
    imageOf C T 3 (M₃ b) (multiply C T hs hC i b z) =
      restrictedFace C T hs hC i b (imageOf C T 4 i z) :=
  (imageOf C T 3 (M₃ b)).apply_symm_apply _

theorem multiply_q (w : Coinvariants.homUnit ((multiAction C T 4).src i)) :
    imageOf C T 3 (M₃ b) (multiply C T hs hC i b (toDegree C T 4 i w)) =
      (q₄).rangeRestrict (RibbonOperators.glue C T i b (Coinvariants.fromUnit _ w)) := by
  rw [multiply_value]
  unfold imageOf toDegree
  rw [Coinvariants.reads_quotient, restricted_value]

end LeanK6.Divisibility.RootForms.Refinement
end
