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

public import LeanK6.Moduli.Stacks.Presentations.StackMap
public import LeanK6.Moduli.Stacks.Orbifolds.Lemma41

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic.SmoothProperMetricStack
open CategoryTheory Orbifold Uniformization ChartMaps Topology Filter Set
open scoped Classical ContDiff CategoryTheory.Prod
attribute [local instance] InnerProductSpace.complexToReal
set_option synthInstance.maxSize 7200
set_option maxHeartbeats 1400000
open Orbifold.Coproduct

namespace Map

variable {A D Z : MetricPresentation} (f : Map A D Z)
    (E : LocalSystem Z.Orb) (ss : E.Semisimple) (a : E.H)

def pullForm (d : D.Orb) : A.Section (E.pull (f.fiber d)) :=
  fun i =>
    ⟨(A.normal i).differential _ ((E.pull (f.fiber d)).pullZ (A.includePart i)
      (E.pullZ (f.fiber d) (Z.canonical.lift E ss a))),by
      rw [← (f.admissible d).pull E ss a,
        ← A.harmonic_eq _ (f.semisimple E ss d) _ i]
      exact (A.harmonic _ _ _ i).property⟩

theorem canonical (d : D.Orb) :
    f.pullForm E ss a d =
      A.harmonic (E.pull (f.fiber d)) (f.semisimple E ss d) (E.pullH (f.fiber d) a) := by
  funext i
  apply Subtype.ext
  rw [A.harmonic_eq,(f.admissible d).pull E ss a]
  rfl

end Map

variable {A D Z : MetricPresentation} (f : Map A D Z) (E : LocalSystem Z.Orb)
    (ss : E.Semisimple) (a : E.H) {d d' : D.Orb} (γ : d ⟶ d')

def coefficients (X : MetricPresentation) : CanonicalForms X.Orb where
  Form := X.Section
  representative := X.harmonic
  push := fun P => X.coefficientMap P
  natural := fun P s t c => X.natural P s t c

def Map.restrictions : A.coefficients.Family D.Orb Z.Orb where
  map := f.family
  pullback d L s b := f.pullForm L s b d
  semisimple d L s := f.semisimple L s d
  canonical d L s b := f.canonical L s b d

theorem lemma_4_1 :
    f.pullForm E ss a d' = A.coefficientMap (f.parallel E γ) (f.pullForm E ss a d) :=
  (f.restrictions.lemma_4_1 E ss a γ).2.2

end LeanK6.Divisibility.Algebraic.SmoothProperMetricStack
end
