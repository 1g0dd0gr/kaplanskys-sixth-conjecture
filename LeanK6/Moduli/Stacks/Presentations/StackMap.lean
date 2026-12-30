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

public import LeanK6.Moduli.Stacks.Presentations.Stack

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

structure Map (A D Z : MetricPresentation) where
  target : A.I → D.I → Z.I
  alg : ∀ i j, Morphism (A.part i) (D.part j) (Z.part (target i j))

namespace Map

variable {A D Z : MetricPresentation} (f : Map A D Z)

def parts (i : A.I) (j : D.I) :=
  (f.alg i j).family (A.metric i) (D.metric j)

def family : D.Orb ⥤ A.Orb ⥤ Z.Orb :=
  slices A.charts D.charts Z.charts f.target f.parts

def fiber (d : D.Orb) : A.Orb ⥤ Z.Orb := f.family.obj d

theorem on_part (i : A.I) (j : D.I) (d : (D.charts j).Orb) :
    A.includePart i ⋙ f.fiber ((D.includePart j).obj d) =
      (f.alg i j).fiber (A.metric i) (D.metric j) d ⋙ Z.includePart (f.target i j) :=
  slices_component A.charts D.charts Z.charts f.target f.parts i d

theorem on_path (i : A.I) {j : D.I} {d d' : (D.charts j).Orb} (γ : d ⟶ d')
    (x : (A.charts i).Orb) :
    (f.family.map ((D.includePart j).map γ)).app ((A.includePart i).obj x) =
      (Z.includePart (f.target i j)).map (((f.parts i j).map γ).app x) :=
  slices_map A.charts D.charts Z.charts f.target f.parts i γ x

theorem admissible (d : D.Orb) : A.canonical.Admissible Z.canonical (f.fiber d) :=
  slices_admissible A.charts D.charts Z.charts f.target f.parts
    (fun i => (A.normal i).canonical) (fun l => (Z.normal l).canonical)
    (fun i j x => ((f.alg i j).regular (A.metric i) (D.metric j)
      (Z.metric (f.target i j)) x).admissible) d

variable (E : LocalSystem Z.Orb) (ss : E.Semisimple) (a : E.H)
    {d d' : D.Orb} (γ : d ⟶ d')

def parallel : (E.pull (f.fiber d)).Flat (E.pull (f.fiber d')) := E.forward (f.family.map γ)

def reverse : (E.pull (f.fiber d')).Flat (E.pull (f.fiber d)) := E.backward (f.family.map γ)

theorem parallel_at (x : A.Orb) (v : E.fiber ((f.fiber d).obj x)) :
    (f.parallel E γ).app x v = E.parallel ((f.family.map γ).app x) v := rfl

theorem flat_iso :
    let P := f.parallel E γ
    let Q := f.reverse E γ
    (∀ x v, Q.app x (P.app x v) = v) ∧ (∀ x v, P.app x (Q.app x v) = v) :=
  ⟨E.backward_forward _,E.forward_backward _⟩

theorem prism :
    (f.parallel E γ).pushH (E.pullH (f.fiber d) a) = E.pullH (f.fiber d') a :=
  E.prism_class (f.family.map γ) a

include ss in
theorem semisimple (d : D.Orb) : (E.pull (f.fiber d)).Semisimple :=
  (f.admissible d).semisimple E ss

end Map

end LeanK6.Divisibility.Algebraic.SmoothProperMetricStack
end
