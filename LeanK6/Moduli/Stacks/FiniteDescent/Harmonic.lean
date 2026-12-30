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

public import LeanK6.Moduli.Stacks.FiniteDescent.Average
public import LeanK6.Moduli.Stacks.FiniteDescent.Covering

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.FiniteDescent
open CategoryTheory LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic
open LeanK6.Divisibility.Orbifold GeneralForms Presentations
open Set Filter Topology
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6000
set_option maxHeartbeats 960000
variable {A B C : Orbifold.Atlas} {P : Test A.Orb} {Q : Test B.Orb} {R : Test C.Orb}


namespace Covering
open Presents (tests)

variable (D : Covering P) {E : LocalSystem A.Orb} {b : E.Z} {ss : (E.pull P.map).Semisimple}
    {z : E.H} (w : Primitive (F:=P.map) E b (upstairs P E ss z))

theorem normalized : Normalized E (w.adjust D.toSheets) := by
  intro x y g
  obtain ⟨σ,h⟩ := D.jump (A.jump g) ⟨g,rfl⟩
  refine w.evaluate D.toSheets _ 0 σ (fun i => ?_)
  obtain ⟨v,k,e⟩ := h i
  refine ⟨v,k,?_⟩
  have j : Probe.Basic (E.pull P.map) (upstairs P E ss z) :=
    (Probe.harmonic_lift P.metric _ ss (E.pullH P.map z)).basic
  rw [j v e,map_zero]

theorem recover : E.pullZ P.map (w.adjust D.toSheets) = upstairs P E ss z := by
  refine Subtype.ext (funext fun x => funext fun y => funext fun p => ?_)
  obtain ⟨σ,h⟩ := D.image p
  refine w.evaluate D.toSheets (P.map.map p) ((upstairs P E ss z).val _ _ p) σ (fun i => ?_)
  obtain ⟨v,k⟩ := h i
  exact ⟨v,k.square,(k.compare E ss z).symm⟩

include D in
theorem existence : Existence (tests P) where
  spans := D.spans
  exists_form E s c := by
    obtain ⟨b,rfl⟩ := E.class_surjective c
    let tt := (D.semisimple_iff E).mpr s
    have e : (E.pull P.map).classOf (upstairs P E tt (E.classOf b)) =
        E.pullH P.map (E.classOf b) := (Point.canonical theory P.metric).represents _ _ _
    obtain ⟨w⟩ := Primitive.exists_of_class (F:=P.map) (E:=E) (b:=b) e
    refine ⟨w.adjust D.toSheets,⟨D.normalized w,fun _ => ?_⟩,w.represents D.toSheets⟩
    change Probe.HarmonicPeriod P.metric (E.pull P.map) (E.pullZ P.map (w.adjust D.toSheets))
    rw [D.recover w]
    exact Probe.harmonic_lift _ _ _ _

def canonical : Representatives A.Orb := D.existence.canonical

theorem harmonic (E : LocalSystem A.Orb) (ss : E.Semisimple) (c : E.H) :
    Tested (tests P) E (D.canonical.lift E ss c) := D.existence.harmonic E ss c

theorem admissible : (Point.canonical theory P.metric).Admissible D.canonical P.map where
  semisimple L := (D.semisimple_iff L).mpr
  pull E s c := by
    have h := Probe.harmonic_eq P.metric _ _ ((D.harmonic E s c).2 ())
    change E.pullZ P.map (D.canonical.lift E s c) =
      upstairs P E ((D.semisimple_iff E).mpr s) (E.classOf (D.canonical.lift E s c)) at h
    rw [D.canonical.represents] at h
    exact h.symm

end Covering

end LeanK6.Divisibility.FiniteDescent
end

