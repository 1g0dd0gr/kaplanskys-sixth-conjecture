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

public import LeanK6.Moduli.Stacks.Presentations.Automorphism
public import LeanK6.Moduli.Stacks.DisjointUnions.Family

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic
open CategoryTheory Orbifold Uniformization ChartMaps Topology Filter Set
open scoped Classical ContDiff CategoryTheory.Prod
attribute [local instance] InnerProductSpace.complexToReal
set_option synthInstance.maxSize 7200
set_option maxHeartbeats 1400000
open Orbifold.Coproduct

structure SmoothProperMetricStack where
  I : Type
  [finite : Finite I]
  part : I → Presentation
  metric : ∀ i, ClosedHermitianForm (part i)

attribute [instance] SmoothProperMetricStack.finite

abbrev MetricPresentation := SmoothProperMetricStack

namespace SmoothProperMetricStack

variable (X : MetricPresentation)

abbrev charts (i : X.I) := (X.part i).atlas

def atlas := Coproduct.atlas X.charts

abbrev Orb := X.atlas.Orb

abbrev includePart (i : X.I) : (X.charts i).Orb ⥤ X.Orb := embed X.charts i

def normal (i : X.I) := (X.metric i).normal

def canonical : Representatives X.Orb :=
  representatives X.charts (fun i => (X.normal i).canonical)

abbrev Section (E : LocalSystem X.Orb) :=
  ∀ i, (X.normal i).Section (E.pull (X.includePart i))

def coefficientMap {E L : LocalSystem X.Orb} (t : E.Flat L) (w : X.Section E) : X.Section L :=
  fun i => (X.normal i).coefficientMap (t.restrict (X.includePart i)) (w i)

theorem piece (E : LocalSystem X.Orb) (ss : E.Semisimple) (i : X.I) :
    (E.pull (X.includePart i)).Semisimple :=
  (semisimple_iff X.charts E).mp ss i

def harmonic (E : LocalSystem X.Orb) (ss : E.Semisimple) (a : E.H) : X.Section E :=
  fun i => (X.normal i).harmonic _ (X.piece E ss i) (E.pullH (X.includePart i) a)

theorem harmonic_eq (E : LocalSystem X.Orb) (ss : E.Semisimple) (a : E.H) (i : X.I) :
    (X.harmonic E ss a i).val =
      (X.normal i).differential _ (E.pullZ (X.includePart i) (X.canonical.lift E ss a)) := by
  rw [show E.pullZ (X.includePart i) (X.canonical.lift E ss a) = _ from
    restrict_lift X.charts (fun j => (X.normal j).canonical) E ss a i]
  rfl

theorem natural {E L : LocalSystem X.Orb} (P : E.Flat L)
    (s : E.Semisimple) (t : L.Semisimple) (a : E.H) :
    X.harmonic L t (P.pushH a) = X.coefficientMap P (X.harmonic E s a) := by
  obtain ⟨b,rfl⟩ := E.class_surjective a
  funext i
  apply Subtype.ext
  exact (X.normal i).natural (P.restrict (X.includePart i))
    (X.piece E s i) (X.piece L t i) (E.pullH (X.includePart i) (E.classOf b))

end SmoothProperMetricStack

end LeanK6.Divisibility.Algebraic
end
