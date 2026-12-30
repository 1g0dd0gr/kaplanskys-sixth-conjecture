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

public import LeanK6.Moduli.Stacks.Uniformization.Branch
public import LeanK6.Moduli.Stacks.Orbifolds.Restriction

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
variable {D : Normal A} {K : Normal B} {F G : A.Orb ⥤ B.Orb}

variable (E : LocalSystem B.Orb) (s : E.Semisimple) (a : E.H)

def sectionForms (D : Normal A) : CanonicalForms A.Orb where
  Form := D.Section
  representative := D.harmonic
  push := fun t => D.coefficientMap t
  natural := fun t s r b => Subtype.ext (D.natural t s r b)

namespace Analytic
variable (h : D.Analytic K F)

def restriction : D.Section (E.pull F) :=
  ⟨D.differential (E.pull F) (E.pullZ F (K.canonical.lift E s a)),by
    rw [← h.admissible.pull E s a]
    exact D.invariant _ _ _⟩

theorem canonical :
    h.restriction E s a =
      D.harmonic (E.pull F) (h.admissible.semisimple E s) (E.pullH F a) := by
  apply Subtype.ext
  change D.differential _ _ = D.differential _ (D.canonical.lift _ _ _)
  rw [h.admissible.pull]

theorem formula (w : Branch D K F x) (v : D.E) :
    (h.restriction E s a).val x v =
      E.T w.arrow (K.omega E s a w.point (w.tangent v)) :=
  w.evaluate E _ (K.normalized E s a) (K.regular_leg E s a) v

include h in
theorem unique :
    ∃! η : D.Section (E.pull F), ∀ (x : A.Orb) (w : Branch D K F x) (v : D.E),
      η.val x v = E.T w.arrow (K.omega E s a w.point (w.tangent v)) := by
  refine ⟨h.restriction E s a,fun _ => h.formula E s a,fun η r => ?_⟩
  apply Subtype.ext
  funext x
  obtain ⟨w⟩ := (analytic_iff.mp h).2 x
  exact LinearMap.ext fun v => (r x w v).trans (h.formula E s a w v).symm

theorem eq_zero :
    (∀ x v, (h.restriction E s a).val x v = 0) ↔ E.pullH F a = 0 := by
  rw [h.canonical]
  exact D.omega_zero _ _ _

def asRestriction : D.sectionForms.Restriction B.Orb where
  map := F
  pullback := fun L s b => h.restriction L s b
  semisimple := fun L s => h.admissible.semisimple L s
  canonical := fun L s b => h.canonical L s b

variable (k : D.Analytic K G)

theorem equivariant (t : (E.pull F).Flat (E.pull G)) (e : t.pushH (E.pullH F a) = E.pullH G a) :
    k.restriction E s a = D.coefficientMap t (h.restriction E s a) :=
  h.asRestriction.transport k.asRestriction E s a t e

theorem homotopy (α : F ⟶ G) :
    k.restriction E s a = D.along E α (h.restriction E s a) :=
  h.asRestriction.homotopy k.asRestriction E s a α

end Analytic

theorem Hol.local_restriction {f : A.Map B} (h : D.Hol K f) :
    h.pull E (K.omega E s a) = (h.analytic.restriction E s a).val := by
  funext x
  apply LinearMap.ext
  intro v
  rw [h.analytic.formula E s a (h.branch x) v]
  exact (E.id _ ((K.omega E s a) (f.induced.obj x) (h.tangentMap x v))).symm

theorem Hol.canonical_on_charts {f : A.Map B} (h : D.Hol K f) :
    h.pull E (K.omega E s a) =
      D.omega (E.pull f.induced) (h.analytic.admissible.semisimple E s) (E.pullH f.induced a) := by
  rw [h.local_restriction,h.analytic.canonical]
  rfl

end Normal

end LeanK6.Divisibility.Uniformization
end
