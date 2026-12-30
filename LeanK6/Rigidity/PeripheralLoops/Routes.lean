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

public import LeanK6.Rigidity.PeripheralLoops.Region

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.BoundaryRigidity.Peripheral

open CategoryTheory Topology Filter
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open Moduli Orbifold
open scoped unitInterval Classical



namespace Plane
open Paths

def center : P := ⟨(1:ℂ)/2,by norm_num⟩

theorem centered (b : Bool) : center ∈ sheet b := .inl (by norm_num [clear,center])

abbrev Loops := Based center

variable {x y : P} {b : Bool}

def includeSheet (b : Bool) : C(↥(sheet b),P) := ⟨Subtype.val,continuous_subtypeVal⟩

def reach (h : x ∈ sheet b) : atPoint center ⟶ atPoint x :=
  (FundamentalGroupoid.map (includeSheet b)).map
    (walk (PathConnectedSpace.somePath (⟨center,centered b⟩ : ↥(sheet b)) ⟨x,h⟩))

theorem reach_center (b : Bool) : reach (centered b) = 𝟙 (atPoint center) := by
  let z : ↥(sheet b) := ⟨center,centered b⟩
  have e : walk (PathConnectedSpace.somePath z z) = 𝟙 (atPoint z) :=
    (walk_homotopic (SimplyConnectedSpace.paths_homotopic _ (Path.refl z))).trans (walk_refl z)
  unfold reach
  rw [e]
  exact (FundamentalGroupoid.map (includeSheet b)).map_id _

theorem along (p : Path x y) (h : ∀ t, p t ∈ sheet b)
    (a : x ∈ sheet b) (d : y ∈ sheet b) :
    reach a ≫ walk p = reach d := by
  let u : ↥(sheet b) := ⟨x,a⟩
  let v : ↥(sheet b) := ⟨y,d⟩
  let z : ↥(sheet b) := ⟨center,centered b⟩
  let q : Path u v := ⟨⟨fun t => ⟨p t,h t⟩,p.continuous.subtype_mk _⟩,
    Subtype.ext p.source,Subtype.ext p.target⟩
  let F := FundamentalGroupoid.map (includeSheet b)
  have e : F.map (walk q) = walk p := by
    change FundamentalGroupoid.fromPath ((Path.Homotopic.Quotient.mk q).map (includeSheet b)) = _
    rw [← Path.Homotopic.Quotient.mk_map]
    have k : q.map (includeSheet b).continuous = p := Path.ext rfl
    rw [k]
    rfl
  have f : walk (PathConnectedSpace.somePath z u) ≫ walk q =
      walk (PathConnectedSpace.somePath z v) := by
    rw [← walk_trans]
    exact walk_homotopic (SimplyConnectedSpace.paths_homotopic _ _)
  rw [← e]
  exact (F.map_comp _ _).symm.trans (congrArg F.map f)

theorem arrive (p : Path center y) (h : ∀ t, p t ∈ sheet b) (d : y ∈ sheet b) :
    walk p = reach d := by
  have e := along p h (centered b) d
  rwa [reach_center,Category.id_comp] at e

def switch (h : clear x.val) : Loops :=
  reach (both.mpr h).1 ≫ Groupoid.inv (reach (both.mpr h).2)

theorem switch_along (p : Path x y) (h : ∀ t, clear (p t).val) (a : clear x.val)
    (d : clear y.val) : switch d = switch a := by
  rw [switch,switch,← along p (fun t => (both.mpr (h t)).1) (both.mpr a).1,
    ← along p (fun t => (both.mpr (h t)).2) (both.mpr a).2]
  simp only [Groupoid.inv_eq_inv,IsIso.inv_comp,Category.assoc,IsIso.hom_inv_id_assoc]

theorem switch_center (h : clear center.val) : switch h = 1 := by
  rw [switch,reach_center,reach_center,Category.id_comp,Groupoid.inv_eq_inv,IsIso.inv_id]
  rfl

end Plane

end LeanK6.Divisibility.BoundaryRigidity.Peripheral
end
