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
public import LeanK6.Rigidity.BoundaryForms.Graded
public import LeanK6.Moduli.RootStacks.Atlases.Derivative
public import LeanK6.Rigidity.PeriodForms.Transport

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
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
open DiskBraids DiskBraids.Cable Moduli BoundaryRigidity
open scoped unitInterval TensorProduct CategoryTheory.Prod

variable {J : Type*} [Ring J] [HopfAlgebra ℂ J]
  {ι : Type} [DecidableEq ι] {C : ι → Label ℂ J} {T : Crossing ℂ J} {p : List ι}
  {G : Type} [Group G]
  {u : Period ℂ G (Dual ℂ (invSpace (Label.act (wordOf C p))))}
  {law : BraidRelations C T p u} {r : ℕ} [NeZero r] (D : DiskLaw law r)
  (sem : Semisimple (u.T.comp D.disk))

open RootSpace
variable [Fintype ι] [IsSemisimpleRing J]
  {m : ℕ} [Fact (2 ≤ m)] {hm : 2 ≤ m}
  {i : (pieces C T m).index} {hi : hits C T m (tally p) i} {D} (A : Block D hm hi)
local notation "hβ" => (rfl : Coinvariants.contents C T m i = Coinvariants.contents C T m i)
local notation "Ω" => stack r hm
local notation "Z" => degreeBlock C T m i

def chamberRead (x : Room m r) :
    (A.byDegree hβ).fiber (RootSpace.point x.base) ≃ₗ[ℂ] Dual ℂ Z :=
  letI := fiber_finite (C := C) (T := T) (p := p) m hi
  (A.atDegree hβ (RootSpace.point x.base)).symm.trans
    ((A.coefficients.parallel (RootSpace.atLabel x)).trans
      ((read hm A.ρ x.label).trans (imageOf C T m i).dualMap))

theorem chamber_read (x : Room m r) (v : Directions m r) (z : Z) :
    letI := fiber_finite (C := C) (T := T) (p := p) m hi
    chamberRead A x (A.gradedForm hβ x.base (identify x v)) z =
      Tangent.differential Ω ((Ω).form A.ρ A.a) x.label v (imageOf C T m i z) := by
  have := fiber_finite (C := C) (T := T) (p := p) m hi
  rw [A.graded_value]
  change read hm A.ρ x.label (A.coefficients.parallel (atLabel x)
    ((A.atDegree hβ (RootSpace.point x.base)).symm (A.atDegree hβ (RootSpace.point x.base) (A.onCurvesForm x.base (identify x v))))) (imageOf C T m i z) = _
  rw [LinearEquiv.symm_apply_apply]
  erw [at_label A.coefficients A.semisimple A.cl x v, LocalSystem.parallel_T]
  exact congrArg (fun l => l (imageOf C T m i z)) (read_field hm A.ρ A.split A.a x.label v)

variable {n : ℕ} [Fact (2 ≤ n)] {f : Twisted n r →* Twisted m r}
    (F : Slice (Fact.out : 2 ≤ n) hm f)

def sideRead (x : Room n r) :
    ((A.byDegree hβ).pull (RootSpace.onCurve F)).fiber (RootSpace.point x.base) ≃ₗ[ℂ]
        Dual ℂ Z :=
  ((A.byDegree hβ).parallel (toTarget F x)).trans (chamberRead A (target F x))

theorem side_read (x : Room n r) (v : Directions n r) (z : Z) :
    letI := fiber_finite (C := C) (T := T) (p := p) m hi
    sideRead A F x (RootSpace.pullback F (A.byDegree hβ) (A.gradedForm hβ)
      x.base (identify x v)) z =
    Tangent.pullForm F.chart (s := stack r (Fact.out : 2 ≤ n)) (t := Ω) F.hol
      ((Ω).form A.ρ A.a) x.label v (imageOf C T m i z) := by
  have := fiber_finite (C := C) (T := T) (p := p) m hi
  rw [pullback_at F (A.byDegree hβ) _ (A.graded_harmonic hβ).1, pull_apply]
  rw [sideRead, LinearEquiv.trans_apply]
  erw [LocalSystem.parallel_T]
  exact chamber_read A (target F x) (F.direction x.label v) z

end LeanK6.Divisibility.RootForms.Refinement
end
