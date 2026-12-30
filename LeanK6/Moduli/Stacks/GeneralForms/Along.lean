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

public import LeanK6.Moduli.Stacks.GeneralForms.Coordinate

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 7500
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 6000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic LeanK6.Divisibility.Orbifold
open LeanK6.PeriodMaps.Harmonic.Elliptic
open ClosedHermitianForm (coords)
open Topology Filter Metric Set
open scoped RealInnerProductSpace ContDiff
attribute [local instance] InnerProductSpace.complexToReal

namespace LeanK6.Divisibility.GeneralForms

variable {A B D : Type} [Groupoid.{0} A] [Groupoid.{0} B] [Groupoid.{0} D]

namespace Test

variable (P : Test A) (E : LocalSystem A) (z : E.H) (p : Point P.model)

def atModel : RealMap P.metric.K.E (E.fiber (P.map.obj p)) :=
  BoundaryRigidity.Tangent.differential P.metric
    (P.metric.form (Point.rho (E.pull P.map) p)
      (Point.restrict (E.pull P.map) p (E.pullH P.map z))) p.lift

variable {r : Representatives A}
    (h : (Point.canonical theory P.metric).Admissible r P.map)

include h in
theorem atModel_eq (ss : E.Semisimple) (v : P.metric.K.E) :
    P.value E (r.lift E ss z) p v = P.atModel E z p v := by
  unfold value
  rw [← h.pull E ss z]
  exact Probe.canonical_value _ _ _ _ _ _

variable {a : Representatives B} (L : LocalSystem B) (ss : L.Semisimple) (c : L.H)
    {F G : A ⥤ B} (hf : r.Admissible a F) (hg : r.Admissible a G) (α : F ⟶ G)

include h ss hf hg in
theorem along (v : P.metric.K.E) :
    P.atModel (L.pull G) (L.pullH G c) p v =
      L.parallel (α.app (P.map.obj p)) (P.atModel (L.pull F) (L.pullH F c) p v) := by
  have d := P.canonical (L.pull F) h (hf.semisimple L ss) (L.pullH F c)
  have d' := P.canonical (L.pull G) h (hg.semisimple L ss) (L.pullH G c)
  rw [hf.pull L ss c] at d
  rw [hg.pull L ss c] at d'
  rw [← P.atModel_eq _ _ _ h (hf.semisimple L ss),← P.atModel_eq _ _ _ h (hg.semisimple L ss),
    hf.pull L ss c,hg.pull L ss c]
  exact P.transport_value α L _ d d' p v

variable {Q : Test B}

theorem pull_value (φ : P.Lift Q F) {b : L.Z} (H : Q.Harmonic L b) (v : P.metric.K.E) :
    P.value (L.pull F) (L.pullZ F b) p v = P.atModel (L.pull F) (L.pullH F (L.classOf b)) p v :=
  Probe.form _ _ _ (P.lift_harmonic Q L _ φ H) p v

theorem along_lift (φ : P.Lift Q F) (ψ : P.Lift Q G) {b : L.Z} (H : Q.Harmonic L b)
    (v : P.metric.K.E) :
    P.atModel (L.pull G) (L.pullH G (L.classOf b)) p v =
      L.parallel (α.app (P.map.obj p))
        (P.atModel (L.pull F) (L.pullH F (L.classOf b)) p v) := by
  rw [← P.pull_value _ _ ψ H,← P.pull_value _ _ φ H]
  exact P.transport_value α L _ (P.lift_harmonic Q L b φ H) (P.lift_harmonic Q L b ψ H) p v

theorem along_hol {k : Representatives B}
    (hk : (Point.canonical theory Q.metric).Admissible k Q.map) (φ : P.Lift Q F)
    (ψ : P.Lift Q G) (v : P.metric.K.E) (tt : L.Semisimple) :
    P.atModel (L.pull G) (L.pullH G c) p v =
      L.parallel (α.app (P.map.obj p)) (P.atModel (L.pull F) (L.pullH F c) p v) := by
  have d := P.along_lift p L α φ ψ (Q.canonical L hk tt c) v
  rw [k.represents] at d
  exact d

end Test

end LeanK6.Divisibility.GeneralForms
end
