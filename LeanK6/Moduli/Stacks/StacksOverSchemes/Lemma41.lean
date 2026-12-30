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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.Model

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic.Fibered
open CategoryTheory
open scoped CategoryTheory.Prod Classical
set_option synthInstance.maxSize 7000

universe u v

namespace Stack

variable {A D Z : Stack.{u,v}} (f : Map A D Z)

open Orbifold

abbrev OneForm (T : Stack.{u,v}) (E : LocalSystem T.Orb) := T.dm.Section E

abbrev Canonical (T : Stack.{u,v}) (E : LocalSystem T.Orb) (ss : E.Semisimple)
    (ω : T.OneForm E) := T.dm.IsCanonical E ss ω

def slice (d : D.Orb) : A.Orb ⥤ Z.Orb := (present f).fiber d

def trajectory {d d' : D.Orb} (γ : d ⟶ d') : slice f d ⟶ slice f d' :=
  (present f).family.map γ

variable (E : LocalSystem Z.Orb) (ss : E.Semisimple) (ω : Z.OneForm E)
    (hω : Z.Canonical E ss ω) {d d' : D.Orb} (γ : d ⟶ d')

def parallel : (E.pull (slice f d)).Flat (E.pull (slice f d')) := E.forward (trajectory f γ)

def inverse : (E.pull (slice f d')).Flat (E.pull (slice f d)) := E.backward (trajectory f γ)

theorem parallel_at (x : A.Orb) (v : E.fiber ((slice f d).obj x)) :
    (parallel f E γ).app x v = E.parallel ((trajectory f γ).app x) v := rfl

theorem flat_iso :
    let P := parallel f E γ
    let Q := inverse f E γ
    (∀ x v, Q.app x (P.app x v) = v) ∧ (∀ x v, P.app x (Q.app x v) = v) :=
  (present f).flat_iso E γ

def pullback (d : D.Orb) : A.dm.Form (E.pull (slice f d)) :=
  (present f).pullback E d ω

include ss in
theorem semisimple (d : D.Orb) : (E.pull (slice f d)).Semisimple :=
  (present f).semisimple E ss d

theorem prism (a : E.H) :
    (parallel f E γ).pushH (E.pullH (slice f d) a) = E.pullH (slice f d') a :=
  (present f).prism E a γ

include hω

theorem canonical (d : D.Orb) :
    ∃ w : A.OneForm (E.pull (slice f d)), A.dm.underlying w = pullback f E ω d ∧
      A.Canonical _ (semisimple f E ss d) w := by
  obtain ⟨a,rfl⟩ := hω
  exact ⟨(present f).pullForm E ss a d,((present f).pullback_harmonic E ss a d).symm,
    E.pullH (slice f d) a,(present f).canonical E ss a d⟩

theorem lemma_4_1 :
    pullback f E ω d' = A.dm.transport (parallel f E γ) (pullback f E ω d) :=
  SmoothProperMetricStack.formula_4_1 (present f) E ss ω hω γ

theorem evaluate_at (i : A.geo.I) (x : (A.part i).atlas.Orb) (v : (A.part i).V) :
    pullback f E ω d' i x v =
      E.parallel ((trajectory f γ).app ((A.dm.includePart i).obj x)) (pullback f E ω d i x v) :=
  SmoothProperMetricStack.evaluate (present f) E ss ω hω γ i x v

end Stack

end LeanK6.Divisibility.Algebraic.Fibered
end
