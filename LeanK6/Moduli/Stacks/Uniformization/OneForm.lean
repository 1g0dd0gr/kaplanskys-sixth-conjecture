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

public import LeanK6.Moduli.Stacks.Uniformization.Family

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Uniformization
open CategoryTheory LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic
open LeanK6.Divisibility.Orbifold GeneralForms Presentations
open Set Filter Topology Metric
open scoped Classical unitInterval ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6000
set_option maxHeartbeats 1200000
variable {A B C : Orbifold.Atlas} {o x y z : A.Orb} {b : B.Orb}

open Elliptic
open scoped RealInnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal

namespace Normal
variable (D : Normal A)

abbrev OneForm (E : LocalSystem A.Orb) := ∀ x : A.Orb, RealMap D.E (E.fiber x)

variable (E : LocalSystem A.Orb) (ss : E.Semisimple) (a : E.H)

def potential (b : E.Z) (x : A.Orb) (z : D.E) := b.val _ _ (D.leg x z)

def differential (b : E.Z) : D.OneForm E := fun x => derivative (D.potential E b x) 0

def omega : D.OneForm E := D.differential E (D.canonical.lift E ss a)

def RegularForm (b : E.Z) := ∀ x, Regular (D.potential E b x) 0

theorem potential_value (x : A.Orb) :
    Regular (D.potential E (D.canonical.lift E ss a) x) 0 ∧ ∀ v,
    D.omega E ss a x v = E.T (A.jump (D.ref x))
      ((chart (A:=A) (D.coord x)).form E (D.canonical.lift E ss a) 0 v) := by
  have k := D.regular E ss a (A.point x) (D.zero x)
  apply Regular.map k (E.T (A.jump (D.ref x)))
  filter_upwards with z
  unfold potential leg
  erw [(D.canonical.lift E ss a).property,D.normalized E ss a,zero_add]
  rfl

theorem regular_leg : D.RegularForm E (D.canonical.lift E ss a) :=
  fun x => (D.potential_value E ss a x).1

variable {E} {L : LocalSystem A.Orb}

def push (t : E.Flat L) (u : D.OneForm E) : D.OneForm L := fun x =>
  letI := Module.restrictScalars ℝ ℂ (E.fiber x)
  letI := Module.restrictScalars ℝ ℂ (L.fiber x)
  letI := IsScalarTower.restrictScalars ℝ ℂ (E.fiber x)
  letI := IsScalarTower.restrictScalars ℝ ℂ (L.fiber x)
  ((t.app x).restrictScalars ℝ).comp (u x)

theorem push_form (t : E.Flat L) {b : E.Z} (h : D.RegularForm E b) :
    D.differential L (t.pushZ b) = D.push t (D.differential E b) := by
  funext x
  apply LinearMap.ext
  exact ((h x).map (t.app x) (g:=D.potential L (t.pushZ b) x)
    (Eventually.of_forall fun _ => rfl)).2

theorem natural (t : E.Flat L) (s : E.Semisimple) (q : L.Semisimple) (a : E.H) :
    D.omega L q (t.pushH a) = D.push t (D.omega E s a) := by
  unfold omega
  rw [D.canonical.natural t s q]
  exact D.push_form t (D.regular_leg E s a)

end Normal

end LeanK6.Divisibility.Uniformization
end

