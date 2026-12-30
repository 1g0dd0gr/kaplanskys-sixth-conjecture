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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.RefineAtlas

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic.Presentation
open Set Filter Topology
open CategoryTheory

variable (P : Presentation)

def orbitSetoid : Setoid P.Obj where
  r x y := Nonempty (x ⟶ y)
  iseqv := ⟨fun _ => ⟨𝟙 _⟩,fun ⟨f⟩ => ⟨inv f⟩,fun ⟨f⟩ ⟨g⟩ => ⟨f ≫ g⟩⟩

abbrev Orbit := _root_.Quotient P.orbitSetoid

def orbit : P.Obj → P.Orbit := _root_.Quotient.mk P.orbitSetoid

theorem orbit_eq {x y : P.Obj} : P.orbit x = P.orbit y ↔ Nonempty (x ⟶ y) :=
  _root_.Quotient.eq

theorem orbit_quotient : IsQuotientMap P.orbit := isQuotientMap_quotient_mk'

theorem orbit_continuous : Continuous P.orbit := P.orbit_quotient.continuous

def reachability : Setoid P.Obj where
  r x y := Nonempty (P.atlas.vertex x ⟶ P.atlas.vertex y)
  iseqv := ⟨fun _ => ⟨𝟙 _⟩,fun ⟨f⟩ => ⟨inv f⟩,fun ⟨f⟩ ⟨g⟩ => ⟨f ≫ g⟩⟩

def orbitComponent : P.Orbit → _root_.Quotient P.reachability :=
  _root_.Quotient.lift (_root_.Quotient.mk P.reachability)
    (fun _ _ h => _root_.Quotient.sound ⟨P.atlas.jump h.some⟩)

theorem orbitComponent_eq {x y : P.Obj} :
    P.orbitComponent (P.orbit x) = P.orbitComponent (P.orbit y) ↔
      Nonempty (P.atlas.vertex x ⟶ P.atlas.vertex y) :=
  _root_.Quotient.eq

theorem orbitComponent_locallyConstant : IsLocallyConstant P.orbitComponent := by
  have h : IsLocallyConstant (P.orbitComponent ∘ P.orbit) := by
    let _ : LocallyPathConnectedSpace P.Obj := Fibered.RefineAtlas.locally P
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_
    filter_upwards [(IsOpen.pathComponent x).mem_nhds (mem_pathComponent_self x)] with y hy
    obtain ⟨p⟩ := mem_pathComponent_iff.mp hy
    exact (P.orbitComponent_eq.mpr ⟨P.atlas.segment ⟦p⟧⟩).symm
  refine IsLocallyConstant.iff_isOpen_fiber.mpr fun i => ?_
  exact IsLocallyConstant.iff_isOpen_fiber.mp h i

theorem orbit_joined {x y : P.Obj} (f : P.atlas.vertex x ⟶ P.atlas.vertex y) :
    Joined (P.orbit x) (P.orbit y) := by
  refine P.atlas.induction (fun {u v} _ =>
    Joined (P.orbit (P.atlas.point u)) (P.orbit (P.atlas.point v))) ?_ ?_
      (fun _ _ h k => h.trans k) f
  · intro u v p
    obtain ⟨p,rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
    exact ⟨p.map P.orbit_continuous⟩
  · intro u v g
    change Joined (P.orbit u) (P.orbit v)
    rw [P.orbit_eq.mpr ⟨g⟩]

theorem orbit_joined_iff {x y : P.Obj} :
    Joined (P.orbit x) (P.orbit y) ↔ Nonempty (P.atlas.vertex x ⟶ P.atlas.vertex y) := by
  refine ⟨fun ⟨p⟩ => P.orbitComponent_eq.mp ?_,fun ⟨f⟩ => P.orbit_joined f⟩
  have e := (P.orbitComponent_locallyConstant.comp_continuous p.continuous).apply_eq_of_preconnectedSpace 0 1
  change P.orbitComponent (p 0) = P.orbitComponent (p 1) at e
  rwa [p.source,p.target] at e

theorem orbit_pathConnected_iff :
    PathConnectedSpace P.Orbit ↔ Nonempty P.Obj ∧
      ∀ x y : P.Obj, Nonempty (P.atlas.vertex x ⟶ P.atlas.vertex y) := by
  rw [pathConnectedSpace_iff]
  constructor
  · rintro ⟨⟨x⟩,h⟩
    obtain ⟨u,_⟩ := P.orbit_quotient.surjective x
    exact ⟨⟨u⟩,fun x y => P.orbit_joined_iff.mp (h _ _)⟩
  · rintro ⟨⟨x⟩,h⟩
    refine ⟨⟨P.orbit x⟩,fun u v => ?_⟩
    obtain ⟨a,rfl⟩ := P.orbit_quotient.surjective u
    obtain ⟨b,rfl⟩ := P.orbit_quotient.surjective v
    exact P.orbit_joined_iff.mpr (h a b)

theorem orbit_connected_iff :
    ConnectedSpace P.Orbit ↔ Nonempty P.Obj ∧
      ∀ x y : P.Obj, Nonempty (P.atlas.vertex x ⟶ P.atlas.vertex y) := by
  constructor
  · intro h
    obtain ⟨x,_⟩ := P.orbit_quotient.surjective (Classical.arbitrary P.Orbit)
    exact ⟨⟨x⟩,fun x y => P.orbitComponent_eq.mp
      (P.orbitComponent_locallyConstant.apply_eq_of_preconnectedSpace _ _)⟩
  · intro h
    have := P.orbit_pathConnected_iff.mpr h
    infer_instance

end LeanK6.Divisibility.Algebraic.Presentation
end
