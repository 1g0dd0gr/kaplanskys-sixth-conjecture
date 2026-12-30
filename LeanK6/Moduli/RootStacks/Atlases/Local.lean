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

public import LeanK6.Moduli.RootStacks.Atlases.Room

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.RootSpace
open CategoryTheory LeanK6.PeriodMaps.Harmonic LeanK6.Divisibility.Orbifold
open Set Filter Topology
open scoped Classical unitInterval
open LeanK6.PeriodMaps.Spheres LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open Moduli Moduli.RootCurve
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5400
variable {m r : ℕ} [NeZero r] [Fact (2 ≤ m)]

namespace Room

variable {Y : Type*} [TopologicalSpace Y]

def Lifts (u : Y → RootCurve m r) (y : Y) : Prop :=
  ∃ U : Set Y, y ∈ U ∧ IsOpen U ∧ ∃ a : C(U, Room m r), ∀ z, (a z).base = u z.val

theorem extend {u : Y → RootCurve m r} {y : Y} {U : Set Y} (o : IsOpen U) (h : y ∈ U)
    (c : Lifts (U.domRestrict u) ⟨y,h⟩) : Lifts u y := by
  obtain ⟨V,t,v,a,ha⟩ := c
  let S : Set Y := Subtype.val '' V
  have k (s : S) : s.val ∈ U := by
    obtain ⟨x,_,e⟩ := s.property
    exact e ▸ x.property
  have j (s : S) : (⟨s.val,k s⟩ : U) ∈ V := by
    obtain ⟨x,hx,e⟩ := s.property
    exact (show x = ⟨s.val,k s⟩ from Subtype.ext e) ▸ hx
  let w : C(S,V) := ⟨fun s => ⟨_,j s⟩,(continuous_subtypeVal.subtype_mk k).subtype_mk j⟩
  exact ⟨S,⟨_,t,rfl⟩,o.isOpenMap_subtypeVal _ v,a.comp w,fun s => ha (w s)⟩

def ofArrow {x : Stable m r} {C : Tree m} (h : x ∈ C.vicinity) {a : RootCurve m r}
    (u : standard h ⟶ a) (p : Labelled m r) (t : p.proj = x) : Room m r :=
  ⟨a,p,C,t.symm ▸ h,eqToHom (by subst x; rfl) ≫ u⟩

theorem ofArrow_iso {x : Stable m r} {C : Tree m} (h : x ∈ C.vicinity) {a : RootCurve m r}
    (u : standard h ⟶ a) (p : Labelled m r) (t : p.proj = x) :
    (ofArrow h u p t).iso.scale = u.scale := by
  subst x
  simp [ofArrow]

theorem family_lifts (F : Family m r Y) (y : Y) : Lifts F.atPoint y := by
  obtain ⟨x,hx⟩ := forget_surjective r (F.atPoint y).base
  obtain ⟨p,rfl⟩ := labelled_surj x
  obtain ⟨U,C,h,L,o,V,a,v,t,c,d,e⟩ := F.labelled_near Fact.out y p hx.symm
  apply extend o h
  let f (s : V) := ofArrow (L.region s.val) (L.arrow s.val) (a s.val) (e s.val s.property)
  have hf : Continuous f := by
    refine continuous _ ((family_cont F).comp (continuous_subtypeVal.comp continuous_subtypeVal))
      (continuousOn_iff_continuous_domRestrict.mp c) continuous_const (fun i => ?_)
    exact ((L.continuous i).comp continuous_subtypeVal).congr (fun s => by
      dsimp only [f,Function.comp_apply]
      rw [ofArrow_iso])
  exact ⟨V,t,v,⟨f,hf⟩,fun _ => rfl⟩

theorem point_lifts {u : Y → RootCurve m r} (hu : Continuous u) (y : Y) : Lifts u y := by
  let U : Set Y := {z | (u z).tree = (u y).tree}
  have o : IsOpen U := (isOpen_discrete {(show Label m from (u y).tree)}).preimage
    (continuous_tree.comp hu)
  let F : Family m r U := {
    atPoint := U.domRestrict u
    tree := (u y).tree
    fixed := fun z => z.property
    base := continuous_base.comp (hu.comp continuous_subtypeVal)
    coeff := fun i => (continuous_coeff i).comp (hu.comp continuous_subtypeVal)
    sections := fun i => (continuous_section i).comp (hu.comp continuous_subtypeVal) }
  exact extend o (show y ∈ U from rfl) (family_lifts F _)

def left : GroupoidEquivalence.Sections (base (m:=m) (r:=r)) :=
  GroupoidEquivalence.Sections.make (fun a => point_lifts (u:=id) continuous_id a)

end Room

end LeanK6.Divisibility.RootSpace
end

