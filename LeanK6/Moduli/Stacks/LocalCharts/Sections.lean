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

public import LeanK6.Moduli.Stacks.GeneralForms.Existence
public import LeanK6.Moduli.Stacks.Orbifolds.ClutchCanonical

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

def Vertical {X : Orbifold.Atlas} {x y : X.Orb} (f : x ⟶ y) : Prop :=
  ∃ g : X.point x ⟶ X.point y, f = X.jump g

theorem vertical_id {X : Orbifold.Atlas} (x : X.Orb) : Vertical (𝟙 x) :=
  ⟨𝟙 _,(X.jump_id _).symm⟩

theorem vertical_comp {X : Orbifold.Atlas} {x y z : X.Orb} {f : x ⟶ y} {g : y ⟶ z}
    (h : Vertical f) (k : Vertical g) : Vertical (f ≫ g) := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := k
  exact ⟨a ≫ b,(X.jump_comp a b).symm⟩

theorem vertical_inv {X : Orbifold.Atlas} {x y : X.Orb} {f : x ⟶ y}
    (h : Vertical f) : Vertical (Groupoid.inv f) := by
  obtain ⟨g,rfl⟩ := h
  refine ⟨Groupoid.inv g,?_⟩
  apply (cancel_mono (X.jump g)).mp
  rw [Groupoid.inv_comp,← X.jump_comp,Groupoid.inv_comp,X.jump_id]
  rfl

structure Presents (P : Test A.Orb) : Prop where
  [full : P.map.Full]
  [faithful : P.map.Faithful]
  reach : ∀ x : A.Orb, ∃ p, Nonempty (A.point (P.map.obj p) ⟶ A.point x)
  basic : ∀ {x y : Point P.model} (f : x ⟶ y), Vertical (P.map.map f) ↔ Point.finish f = x.lift

namespace Presents
variable (D : Presents P)

def choose (x : A.Orb) : Point P.model := (D.reach x).choose

def arrow (x : A.Orb) : A.point (P.map.obj (D.choose x)) ⟶ A.point x :=
  (D.reach x).choose_spec.some

def compare (x : A.Orb) : P.map.obj (D.choose x) ⟶ x := A.jump (D.arrow x)

theorem compare_vertical (x : A.Orb) : Vertical (D.compare x) := ⟨D.arrow x,rfl⟩

def sectionMap : A.Orb ⥤ Point P.model :=
  have := D.full
  have := D.faithful
  { obj := D.choose
    map := fun {x y} p => P.map.preimage (D.compare x ≫ p ≫ Groupoid.inv (D.compare y))
    map_id := by
      intro x
      apply P.map.map_injective
      rw [P.map.map_preimage,P.map.map_id,Category.id_comp,Groupoid.comp_inv]
    map_comp := by
      intro x y z p q
      apply P.map.map_injective
      simp only [P.map.map_preimage,P.map.map_comp,Category.assoc,Groupoid.inv_eq_inv,
        IsIso.inv_hom_id_assoc] }

theorem map_section {x y : A.Orb} (p : x ⟶ y) :
    P.map.map (D.sectionMap.map p) = D.compare x ≫ p ≫ Groupoid.inv (D.compare y) := by
  have := D.full
  exact P.map.map_preimage _

def counit : D.sectionMap ⋙ P.map ⟶ 𝟭 A.Orb where
  app x := D.compare x
  naturality {x y} p := by
    change P.map.map (D.sectionMap.map p) ≫ D.compare y = D.compare x ≫ p
    rw [D.map_section,Category.assoc,Category.assoc,Groupoid.inv_comp,Category.comp_id]

def chartCounit : ChartIso (D.sectionMap ⋙ P.map) (𝟭 A.Orb) :=
  ⟨D.counit,D.compare_vertical⟩

theorem section_finish {x y : A.Orb} (p : x ⟶ y) (h : Vertical p) :
    Point.finish (D.sectionMap.map p) = (D.choose x).lift := by
  apply (D.basic _).mp
  rw [D.map_section]
  exact vertical_comp (D.compare_vertical x) (vertical_comp h (vertical_inv (D.compare_vertical y)))

def undo (p : Point P.model) : D.sectionMap.obj (P.map.obj p) ⟶ p :=
  have := D.full
  P.map.preimage (D.compare (P.map.obj p))

theorem map_undo (p : Point P.model) : P.map.map (D.undo p) = D.compare (P.map.obj p) := by
  have := D.full
  exact P.map.map_preimage _

theorem undo_basic (p : Point P.model) :
    Point.finish (D.undo p) = (D.choose (P.map.obj p)).lift := by
  apply (D.basic _).mp
  rw [D.map_undo]
  exact D.compare_vertical _

def unit : P.map ⋙ D.sectionMap ⟶ 𝟭 (Point P.model) where
  app := D.undo
  naturality {x y} p := by
    have := D.faithful
    apply P.map.map_injective
    change P.map.map (D.sectionMap.map (P.map.map p) ≫ D.undo y) = P.map.map (D.undo x ≫ p)
    rw [P.map.map_comp,P.map.map_comp,D.map_undo,D.map_undo,D.map_section,
      Category.assoc,Category.assoc,Groupoid.inv_comp,Category.comp_id]

def equiv : Point P.model ≌ A.Orb where
  functor := P.map
  inverse := D.sectionMap
  unitIso := (NatIso.ofComponents (fun p => asIso (D.undo p)) (fun f => D.unit.naturality f)).symm
  counitIso := NatIso.ofComponents (fun p => asIso (D.compare p)) (fun f => D.counit.naturality f)
  functor_unitIso_comp x := by
    change P.map.map (inv (D.undo x)) ≫ D.compare (P.map.obj x) = 𝟙 _
    rw [← D.map_undo,← P.map.map_comp,IsIso.inv_hom_id,P.map.map_id]

end Presents

end LeanK6.Divisibility.Presentations
end

