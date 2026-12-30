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

public import LeanK6.Moduli.Stacks.FiniteDescent.Harmonic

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


variable (D : Presents P)

theorem unit_lift {x y : A.Orb} (p : x ⟶ y) :
    Groupoid.inv (D.compare x) ≫ P.map.map (D.sectionMap.map p) =
      p ≫ Groupoid.inv (D.compare y) := by
  rw [D.map_section,← Category.assoc,Groupoid.inv_comp,Category.id_comp]

theorem back (x : Point P.model) :
    P.map.map (inv (D.undo x)) = Groupoid.inv (D.compare (P.map.obj x)) := by
  rw [← D.map_undo,Groupoid.inv_eq_inv,Functor.map_inv]

theorem back_finish (x : Point P.model) :
    Point.finish (inv (D.undo x)) = x.lift :=
  (D.basic _).mp (by rw [back]; exact vertical_inv (D.compare_vertical _))

theorem unit_match {x y : Point P.model} (p : x ⟶ y) :
    Matched P p (D.sectionMap.map (P.map.map p)) (Groupoid.inv (D.compare (P.map.obj x)))
      (Groupoid.inv (D.compare (P.map.obj y))) := by
  rw [← back D x,← back D y]
  refine Matched.move _ _ ?_ (back_finish D x) (back_finish D y)
  have h := D.unit.naturality p
  change D.sectionMap.map (P.map.map p) ≫ D.undo y = D.undo x ≫ p at h
  rw [← cancel_mono (D.undo y),Category.assoc,h,IsIso.inv_hom_id_assoc,Category.assoc,
    IsIso.inv_hom_id,Category.comp_id]

def ofPresents : Covering P where
  I := Unit
  tip x _ := D.choose x
  meet x _ := Groupoid.inv (D.compare x)
  vertical x _ := vertical_inv (D.compare_vertical x)
  basic u := (D.basic u).mpr
  spans := D.spans
  jump u k := ⟨Equiv.refl _,fun _ => ⟨D.sectionMap.map u,unit_lift D u,D.section_finish u k⟩⟩
  image u := ⟨Equiv.refl _,fun _ => ⟨D.sectionMap.map (P.map.map u),unit_match D u⟩⟩

end LeanK6.Divisibility.FiniteDescent
end

