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

namespace ResolutionMap

variable {X Y Z : Type} [Groupoid.{0} X] [Groupoid.{0} Y] [Groupoid.{0} Z]

structure Lift (R : Resolution X Y) (L : X ⥤ Z) where
  obj : Y → Z
  exact_obj : ∀ x, L.obj x = obj (R.proj.obj x)
  equal : ∀ x y (p : x ⟶ y) (e : R.proj.obj x = R.proj.obj y), R.proj.map p = eqToHom e →
    L.map p = eqToHom (exact_obj x) ≫ eqToHom (congrArg obj e) ≫ eqToHom (exact_obj y).symm

namespace Lift
variable {R : Resolution X Y} {L : X ⥤ Z} (d : Lift R L)

theorem equality (y : Y) : L.obj (R.sectionMap.obj y) = d.obj y :=
  (d.exact_obj (R.choose y)).trans (congrArg d.obj (R.over y))

def descend : Y ⥤ Z where
  obj := d.obj
  map {x y} p := eqToHom (d.equality x).symm ≫ L.map (R.sectionMap.map p) ≫ eqToHom (d.equality y)
  map_id _ := by rw [R.sectionMap.map_id,L.map_id,Category.id_comp,eqToHom_trans,eqToHom_refl]
  map_comp p q := by
    simp only [R.sectionMap.map_comp,L.map_comp,Category.assoc,eqToHom_trans_assoc,eqToHom_refl,
      Category.id_comp]

theorem map_lift (x : X) : L.map (R.liftIdentity x) =
    eqToHom (d.equality (R.proj.obj x)) ≫ eqToHom (d.exact_obj x).symm := by
  rw [d.equal _ _ _ _ (R.proj_identity x),eqToHom_trans,eqToHom_trans,eqToHom_trans]

theorem square {x y : X} (p : x ⟶ y) :
    L.map p = eqToHom (d.exact_obj x) ≫ d.descend.map (R.proj.map p) ≫ eqToHom (d.exact_obj y).symm := by
  have h := congrArg L.map (R.lift_natural p)
  rw [L.map_comp,L.map_comp,d.map_lift,d.map_lift] at h
  apply (cancel_epi (eqToHom (d.equality (R.proj.obj x)) ≫ eqToHom (d.exact_obj x).symm)).mp
  rw [← h]
  simp only [descend,Category.assoc,eqToHom_trans_assoc,eqToHom_trans,
    eqToHom_refl,Category.id_comp]

theorem factor : L = R.proj ⋙ d.descend := CategoryTheory.Functor.ext d.exact_obj (fun _ _ p => d.square p)

variable [L.Full] [L.Faithful]

omit [L.Full] in
theorem faithful : d.descend.Faithful := by
  constructor
  intro a b f g h
  obtain ⟨x,rfl⟩ := R.onto a
  obtain ⟨y,rfl⟩ := R.onto b
  obtain ⟨p,rfl⟩ := R.proj.map_surjective f
  obtain ⟨q,rfl⟩ := R.proj.map_surjective g
  exact congrArg R.proj.map (L.map_injective ((d.square p).trans (by rw [h,← d.square])))

omit [L.Faithful] in
theorem full : d.descend.Full := by
  constructor
  intro a b f
  obtain ⟨x,rfl⟩ := R.onto a
  obtain ⟨y,rfl⟩ := R.onto b
  obtain ⟨p,h⟩ := L.map_surjective (eqToHom (d.exact_obj x) ≫ f ≫ eqToHom (d.exact_obj y).symm)
  rw [d.square] at h
  exact ⟨R.proj.map p,(cancel_mono _).mp ((cancel_epi _).mp h)⟩

end Lift
end ResolutionMap

end LeanK6.Divisibility.Presentations
end

