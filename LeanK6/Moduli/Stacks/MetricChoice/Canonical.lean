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

public import LeanK6.Moduli.Stacks.MetricChoice.Differential

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7000

namespace LeanK6.Divisibility.Uniformization.Normal
open CategoryTheory Topology Set Filter Metric
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic
open LeanK6.Divisibility.Orbifold GeneralForms Presentations
open scoped Classical ContDiff
attribute [local instance] InnerProductSpace.complexToReal

variable {A : Orbifold.Atlas} {D K L : Normal A} {x : A.Orb}

variable (h : D.Analytic K (𝟭 A.Orb)) (E : LocalSystem A.Orb) (ss : E.Semisimple) (a : E.H)

include h

theorem canonical_eq_of_analytic_id :
    D.canonical.lift E ss a = K.canonical.lift E ss a := by
  obtain ⟨w,rfl⟩ := E.class_surjective a
  exact h.admissible.pull E ss (E.classOf w)

theorem omega_branch_of_analytic_id (b : Branch D K (𝟭 A.Orb) x) (v : D.E) :
    D.omega E ss a x v = E.T b.arrow (K.omega E ss a b.point (b.tangent v)) := by
  unfold omega
  rw [canonical_eq_of_analytic_id h E ss a]
  exact h.formula E ss a b v

theorem omega_rechart_of_analytic_id (f : Rechart D K x) (v : D.E) :
    D.omega E ss a x v = K.omega E ss a x (f.tangent v) :=
  (omega_branch_of_analytic_id h E ss a f.branch v).trans (E.id _ _)

theorem chart_form_of_analytic_id {p q : A.Obj} {z : D.E}
    (f : Change A (D.c p) (K.c q) z) (n : f.φ z ∈ ball 0 (K.r q)) (v : D.E) :
    (chart (A:=A) (D.c p)).form E (D.canonical.lift E ss a) z v =
      E.T (A.jump f.base) ((chart (A:=A) (K.c q)).form E (K.canonical.lift E ss a)
        (f.φ z) (f.tangent v)) := by
  rw [canonical_eq_of_analytic_id h E ss a]
  exact (f.pull E _ (K.normalized E ss a) (K.regular E ss a q n)).2 v

end LeanK6.Divisibility.Uniformization.Normal
end

