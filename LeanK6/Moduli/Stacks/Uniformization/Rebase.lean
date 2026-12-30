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

public import LeanK6.Moduli.Stacks.Uniformization.Geometry
public import LeanK6.Moduli.Stacks.Uniformization.Transfer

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


namespace Presentation
variable {P : Test A.Orb} {Q : Test B.Orb} {R : Test C.Orb}

variable (H : Presents P)

def geometry : Geometry A where
  base := root P
  connected := reaches H
  metric := transferred P.metric.K (groupEquiv H) (identify H) (move H)

def rebase : Cover.Map P.model (universal (root P)) where
  hom := (groupEquiv H).toMonoidHom
  map := identify H
  equiv := move H

theorem chart (u : P.model.space) (z : P.metric.K.E) :
    (geometry H).metric.c (identify H u) z = identify H (P.metric.K.c u z) := by
  change identify H (P.metric.K.c ((identify H).symm (identify H u)) z) = _
  rw [Equiv.symm_apply_apply]

theorem natural_run {p q : Point P.model} (f : p ⟶ q) :
    run P p.lift ≫ P.map.map f = monodromy P (Point.label f) ≫ run P q.lift := by
  change P.map.map (Point.edge (seed P) p 1) ≫ P.map.map f =
    P.map.map (Point.edge (seed P) (seed P) (Point.label f)) ≫ P.map.map (Point.edge (seed P) q 1)
  rw [← Functor.map_comp,← Functor.map_comp]
  change P.map.map (Point.edge (seed P) q (1 * Point.label f)) =
    P.map.map (Point.edge (seed P) q (Point.label f * 1))
  rw [one_mul,mul_one]

def same_chart : ChartIso (Point.map (rebase H) ⋙ projection (root P)) (P.map ⋙ 𝟭 A.Orb) where
  arrows :=
    { app := fun u => inv (pick (identify H u.lift)).path ≫ run P u.lift
      naturality := by
        intro u v f
        let a := (pick (identify H u.lift)).path
        let b := (pick (identify H v.lift)).path
        change (inv a ≫ monodromy P (Point.label f) ≫ b) ≫ inv b ≫ run P v.lift =
          (inv a ≫ run P u.lift) ≫ P.map.map f
        rw [Category.assoc,Category.assoc,IsIso.hom_inv_id_assoc,Category.assoc,natural_run] }
  jump u := (same _ _).mp (picked (identify H u.lift))

def comparison : P.StackLift (geometry H).coord (𝟭 A.Orb) where
  map := rebase H
  hol u := ⟨id,contDiffAt_id,rfl,Eventually.of_forall fun z => (chart H u z).symm⟩
  square := same_chart H

theorem lift_eq (E : LocalSystem A.Orb) (ss : E.Semisimple) (a : E.H) :
    H.canonical.lift E ss a = (geometry H).canonical.lift E ss a := by
  obtain ⟨w,rfl⟩ := E.class_surjective a
  exact (H.admissible_map (geometry H).presents (Charted.id _) (comparison H)).pull E ss (E.classOf w)

end Presentation

end LeanK6.Divisibility.Uniformization
end

