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

public import LeanK6.Moduli.Stacks.Uniformization.Based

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

def origin (u : Point (universal o)) : Based o := pick u.lift

def projection (o : A.Orb) : Point (universal o) ⥤ A.Orb where
  obj u := (origin u).target
  map {u v} f := inv (origin u).path ≫ (Point.label f : o ⟶ o) ≫ (origin v).path
  map_id u := by
    change inv (origin u).path ≫ 𝟙 o ≫ (origin u).path = _
    rw [Category.id_comp,IsIso.inv_hom_id]
  map_comp {u v w} f g := by
    change inv (origin u).path ≫ ((Point.label f : o ⟶ o) ≫ (Point.label g : o ⟶ o)) ≫ _ = _
    simp only [Category.assoc, IsIso.hom_inv_id_assoc]

instance : (projection o).Full where
  map_surjective {u v} f := by
    refine ⟨Point.edge u v ((origin u).path ≫ f ≫ inv (origin v).path),?_⟩
    change inv (origin u).path ≫ ((origin u).path ≫ f ≫ inv (origin v).path) ≫ (origin v).path = f
    simp only [Category.assoc, IsIso.inv_hom_id_assoc,IsIso.inv_hom_id,Category.comp_id]

instance : (projection o).Faithful where
  map_injective {u v} f g e := by
    apply (Point.labels u v).injective
    exact (cancel_mono (origin v).path).mp ((cancel_epi (inv (origin u).path)).mp e)

theorem basic {u v : Point (universal o)} (f : u ⟶ v) :
    Vertical ((projection o).map f) ↔ Point.finish f = u.lift := by
  let g : o ⟶ o := Point.label f
  change Vertical (inv (origin u).path ≫ (g ≫ (origin v).path)) ↔
    g • (v.lift : Sheet o) = (u.lift : Sheet o)
  rw [← same, ← translate_arrive]
  change arrive (pick u.lift).path = g • arrive (pick v.lift).path ↔ _
  rw [picked,picked,eq_comm]

def Reaches (o : A.Orb) : Prop := ∀ x : A.Orb, Nonempty (o ⟶ x)

def test (s : Model (universal o)) : Test A.Orb := ⟨universal o,s,projection o⟩

theorem presents (s : Model (universal o)) (c : Reaches o) : Presents (test s) where
  full := inferInstanceAs (projection o).Full
  faithful := inferInstanceAs (projection o).Faithful
  reach x := by
    obtain ⟨p⟩ := c x
    obtain ⟨h,_⟩ := (same (pick (arrive p)).path p).mp (picked _)
    exact ⟨⟨arrive p⟩,⟨h⟩⟩
  basic := basic

end LeanK6.Divisibility.Uniformization
end

