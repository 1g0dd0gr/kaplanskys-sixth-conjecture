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

public import LeanK6.Moduli.UniversalCurve.StableFamilies.Along

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open Finset Topology Filter


open CategoryTheory CategoryTheory.Limits Opposite Algebraic.Fibered

namespace Models

variable {X Y Z W : Site} {F : Siteᵒᵖ ⥤ Type 1}


open Universal AlgebraicGeometry

variable {A B D : SchemeOver}

abbrev At (a : B ⟶ space X) (f : Y ⟶ X) := Along a (send f)

namespace At
variable {a : B ⟶ space X} {f : Y ⟶ X}

def pull (u : At a f) (g : Z ⟶ Y) : At a (g ≫ f) :=
  ⟨send g ≫ u.val,by rw [Category.assoc,u.property,send_comp]⟩

end At

structure AlongMap (a : B ⟶ space X) (b : D ⟶ space X) where
  app : ∀ {Y : Site} (f : Y ⟶ X), At a f → At b f
  natural : ∀ {Y Z : Site} (f : Y ⟶ X) (u : At a f) (g : Z ⟶ Y),
    app (g ≫ f) (u.pull g) = (app f u).pull g

namespace AlongMap
variable {a : B ⟶ space X} {b : D ⟶ space X} (L : AlongMap a b)

def target (a : B ⟶ space X) (u : space Y ⟶ B) : Y ⟶ X :=
  (send_surjective (u ≫ a)).choose

def toPoint (a : B ⟶ space X) (u : space Y ⟶ B) : At a (target a u) :=
  ⟨u,(send_surjective (u ≫ a)).choose_spec.symm⟩

def apply (u : space Y ⟶ B) : space Y ⟶ D :=
  (L.app (target a u) (toPoint a u)).val

theorem apply_at (f : Y ⟶ X) (u : At a f) : L.apply u.val = (L.app f u).val := by
  have l : target a u.val = f :=
    send_injective ((toPoint a u.val).property.symm.trans u.property)
  have h (g : Y ⟶ X) (e : target a u.val = g) (w : At a g) (z : u.val = w.val) :
      L.apply u.val = (L.app g w).val := by
    subst g
    exact congrArg (fun y => (L.app _ y).val) (Subtype.ext z)
  exact h f l u rfl

theorem apply_natural (u : space Y ⟶ B) (g : Z ⟶ Y) :
    L.apply (send g ≫ u) = send g ≫ L.apply u := by
  let w := toPoint a u
  exact (L.apply_at _ (w.pull g)).trans (congrArg Subtype.val (L.natural _ w g))

def map : B ⟶ D := AffineCover.byAffine (fun u => L.apply u) L.apply_natural

theorem map_apply (u : space Y ⟶ B) : u ≫ L.map = L.apply u :=
  AffineCover.byAffine_apply _ _ _

theorem map_at (f : Y ⟶ X) (u : At a f) : u.val ≫ L.map = (L.app f u).val :=
  (L.map_apply u.val).trans (L.apply_at f u)

@[reassoc]
theorem over : L.map ≫ b = a := by
  apply over_test
  intro Y u
  rw [← Category.assoc,L.map_apply]
  exact (L.app _ (toPoint a u)).property.trans (toPoint a u).property.symm

theorem mono (k : ∀ {Y : Site} (f : Y ⟶ X), Function.Injective (L.app f)) :
    Mono L.map.left := by
  apply mono_from_test
  intro Y u v e
  have h : u ≫ a = v ≫ a := by rw [← L.over,← Category.assoc,e,Category.assoc]
  let w := toPoint a u
  let z : At a (target a u) := ⟨v,h.symm.trans w.property⟩
  have r : L.app _ w = L.app _ z :=
    Subtype.ext ((L.map_at _ w).symm.trans (e.trans (L.map_at _ z)))
  exact congrArg Subtype.val (k _ r)

end AlongMap

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
