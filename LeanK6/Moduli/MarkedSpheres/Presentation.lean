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

public import LeanK6.Moduli.MarkedSpheres.JointLift

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open LeanK6.PeriodMaps.Spheres
open Topology Filter Finset
open scoped Classical
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open LeanK6.PeriodMaps
open LeanK6.PeriodMaps.Harmonic
open LeanK6.Divisibility.Orbifold
open CategoryTheory

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}

variable {A B : Cover} [TopologicalSpace A.space] [TopologicalSpace B.space]

structure Presentation (f : Cover.Map A B) : Prop where
  cont : Continuous f.map
  onto : Function.Surjective f.map
  openMap : IsOpenMap f.map
  localInj : IsLocallyInjective f.map
  hom : ∀ (x y : A.space) (g : B.group), g • f.map y = f.map x →
    ∃! u : A.group, f.hom u = g ∧ u • y = x

namespace Presentation

variable {f : Cover.Map A B} (h : Presentation f)
include h

theorem unique {x : A.space} {u v : A.group} (hu : f.hom u = f.hom v)
    (e : u • x = v • x) : u = v :=
  (h.hom (v • x) x (f.hom v) (f.equiv _ _).symm).unique ⟨hu,e⟩ ⟨rfl,rfl⟩

theorem covering [ContinuousConstSMul A.group A.space] :
    IsCoveringMap f.map := by
  apply IsQuotientCoveringMap.isCoveringMap _ f.hom.ker
  have same (u : f.hom.ker) (x : A.space) : f.map (u • x) = f.map x := by
    change f.map (u.val • x) = _
    rw [f.equiv,MonoidHom.mem_ker.mp u.property,one_smul]
  refine ⟨h.openMap.isQuotientMap h.cont h.onto,⟨fun u => continuous_const_smul u.val⟩,?_,?_⟩
  · intro x y
    constructor
    · intro e
      obtain ⟨u,⟨hu,eu⟩,_⟩ := h.hom x y 1 ((one_smul _ _).trans e.symm)
      exact ⟨⟨u,hu⟩,eu⟩
    rintro ⟨g,rfl⟩
    exact same g _
  intro x
  obtain ⟨U,o,hx,inj⟩ := h.localInj x
  refine ⟨U,o.mem_nhds hx,?_⟩
  rintro g ⟨_,⟨y,hy,rfl⟩,hz⟩
  exact Subtype.ext (h.unique (u:=g.val) (v:=1)
    ((MonoidHom.mem_ker.mp g.property).trans (map_one f.hom).symm)
    ((inj hz hy (same g y)).trans (one_smul _ _).symm))

theorem maps_faithfully : (Action.chartMap f).Faithful :=
  ⟨fun {_ _} u v e => Subtype.ext (h.unique (congrArg Subtype.val e)
    (u.property.trans v.property.symm))⟩

theorem maps_fully : (Action.chartMap f).Full :=
  ⟨fun {x y} g => by
    obtain ⟨u,⟨a,b⟩,_⟩ := h.hom x.val y.val g.val g.property
    exact ⟨⟨u,b⟩,Subtype.ext a⟩⟩

end Presentation

end LeanK6.Divisibility.Moduli
end
