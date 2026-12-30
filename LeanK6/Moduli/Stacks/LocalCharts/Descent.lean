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

public import LeanK6.Moduli.Stacks.LocalCharts.Sections

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Presentations
open CategoryTheory LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic
open LeanK6.Divisibility.Orbifold GeneralForms
open Set Filter Topology
open scoped Classical unitInterval
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6000
set_option maxHeartbeats 1200000
variable {A B C : Orbifold.Atlas} {P : Test A.Orb} {Q : Test B.Orb} {R : Test C.Orb}

namespace Presents
variable (D : Presents P)

def tests (P : Test A.Orb) : Unit → Test A.Orb := fun _ => P

theorem generated {x y : A.Orb} {f : x ⟶ y} (h : Vertical f) : Generated (tests P) f := by
  obtain ⟨g,rfl⟩ := h
  exact .jump g

include D in
theorem spans : Spans (tests P) := by
  intro x y p
  have e : Generated (tests P) (P.map.map (D.sectionMap.map p)) := .image (P:=tests P) () (D.sectionMap.map p)
  have h := (generated (vertical_inv (D.compare_vertical x))).comp
    (e.comp (generated (D.compare_vertical y)))
  rw [D.map_section] at h
  simpa only [Category.assoc,Groupoid.inv_eq_inv,IsIso.inv_hom_id,IsIso.inv_hom_id_assoc,
    Category.comp_id] using h

variable (E : LocalSystem A.Orb)

include D in
theorem semisimple (ss : E.Semisimple) : (E.pull P.map).Semisimple := by
  have := D.full
  exact fun x => (ss _).onto (f := P.map.mapVertexGroup x) (fun u => P.map.map_surjective u)

include D in
theorem semisimple_iff : (E.pull P.map).Semisimple ↔ E.Semisimple := by
  refine ⟨?_,D.semisimple E⟩
  intro ss
  have : D.sectionMap.Full := inferInstanceAs D.equiv.inverse.Full
  exact D.chartCounit.semisimple E
    (fun x => (ss _).onto (f:=D.sectionMap.mapVertexGroup x) (fun u => D.sectionMap.map_surjective u))

def descend : (E.pull P.map).Z →ₗ[ℂ] E.Z :=
  (E.forward D.counit).pushZ.comp ((E.pull P.map).pullZ D.sectionMap)

theorem represents (b : (E.pull P.map).Z) {c : E.H}
    (h : (E.pull P.map).classOf b = E.pullH P.map c) :
    E.classOf (D.descend E b) = c := by
  have e := congrArg (fun a => (E.forward D.counit).pushH
    ((E.pull P.map).pullH D.sectionMap a)) h
  refine e.trans ?_
  obtain ⟨k,rfl⟩ := E.class_surjective c
  exact E.prism_class D.counit (E.classOf k)

variable (b : (E.pull P.map).Z) (k : Probe.Basic (E.pull P.map) b)
include k

theorem normalized : Normalized E (D.descend E b) := by
  intro x y g
  change E.parallel (D.compare _) (b.val _ _ (D.sectionMap.map (A.jump g))) = 0
  erw [k _ (D.section_finish (A.jump g) ⟨g,rfl⟩),map_zero]

theorem recover : E.pullZ P.map (D.descend E b) = b := by
  refine Subtype.ext (funext fun x => funext fun y => funext fun f => ?_)
  have h := congrArg (b.val _ _) (D.unit.naturality f)
  change b.val _ _ (D.sectionMap.map (P.map.map f) ≫ D.undo y) = b.val _ _ (D.undo x ≫ f) at h
  rw [b.property,b.property,k _ (D.undo_basic x),k _ (D.undo_basic y),map_zero,zero_add,add_zero] at h
  change _ = E.T (P.map.map (D.undo x)) _ at h
  rw [D.map_undo] at h
  change E.parallel (D.compare (P.map.obj x)) (b.val _ _ (D.sectionMap.map (P.map.map f))) = b.val x y f
  erw [h,E.parallel_T]

end Presents

end LeanK6.Divisibility.Presentations
end

