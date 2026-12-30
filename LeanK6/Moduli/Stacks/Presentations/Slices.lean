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

public import LeanK6.Moduli.Stacks.Presentations.ClosedHermitianForm
public import LeanK6.Moduli.Stacks.StackMaps.Equivalence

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

namespace Morphism

variable {A D Z : Presentation} (f : Morphism A D Z)
    (kA : ClosedHermitianForm A) (kD : ClosedHermitianForm D) (kZ : ClosedHermitianForm Z)

def family : D.atlas.Orb ⥤ A.atlas.Orb ⥤ Z.atlas.Orb :=
  LocalMap.slices kA.normal kD.normal f.localMap

def fiber (d : D.atlas.Orb) := (f.family kA kD).obj d

theorem regular (d : D.atlas.Orb) :
    kA.normal.Analytic kZ.normal (f.fiber kA kD d) :=
  LocalMap.analytic _ _ _ f.localMap (f.holomorphic kA.analytic kZ.analytic d)

variable (E : LocalSystem Z.atlas.Orb) (ss : E.Semisimple) (a : E.H)
    {d d' : D.atlas.Orb} (γ : d ⟶ d')

def parallel : (E.pull (f.fiber kA kD d)).Flat (E.pull (f.fiber kA kD d')) :=
  E.forward ((f.family kA kD).map γ)

def reverse : (E.pull (f.fiber kA kD d')).Flat (E.pull (f.fiber kA kD d)) :=
  E.backward ((f.family kA kD).map γ)

theorem parallel_at (x : A.atlas.Orb) (v : E.fiber ((f.fiber kA kD d).obj x)) :
    (f.parallel kA kD E γ).app x v = E.parallel (((f.family kA kD).map γ).app x) v :=
  rfl

theorem flat_iso :
    let P := f.parallel kA kD E γ
    let Q := f.reverse kA kD E γ
    (∀ x v, Q.app x (P.app x v) = v) ∧ (∀ x v, P.app x (Q.app x v) = v) :=
  ⟨E.backward_forward _,E.forward_backward _⟩

theorem prism :
    (f.parallel kA kD E γ).pushH (E.pullH (f.fiber kA kD d) a) =
      E.pullH (f.fiber kA kD d') a :=
  E.prism_class ((f.family kA kD).map γ) a

include kZ ss in
theorem semisimple (d : D.atlas.Orb) : (E.pull (f.fiber kA kD d)).Semisimple :=
  (f.regular kA kD kZ d).admissible.semisimple E ss

def pullForm (d : D.atlas.Orb) : kA.normal.Section (E.pull (f.fiber kA kD d)) :=
  (f.regular kA kD kZ d).restriction E ss a

theorem canonical (d : D.atlas.Orb) :
    f.pullForm kA kD kZ E ss a d =
      kA.normal.harmonic (E.pull (f.fiber kA kD d)) (f.semisimple kA kD kZ E ss d)
        (E.pullH (f.fiber kA kD d) a) :=
  (f.regular kA kD kZ d).canonical E ss a

end Morphism

end LeanK6.Divisibility.Algebraic
end
