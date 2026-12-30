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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.RefineAtlasBase
public import LeanK6.Moduli.Stacks.StackMaps.Objects

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic.Fibered.RefineAtlas
open CategoryTheory Topology Filter Orbifold
open scoped CategoryTheory.Prod Classical
set_option synthInstance.maxSize 7000

variable (P : Presentation) {S : Affine} (p : Regular S P.U)

def onPoints : C(S.C,P.atlas.Obj) :=
  ⟨P.point.symm ∘ p.map,P.point.symm.continuous.comp p.continuous⟩

abbrev atlas := Pull.atlas (onPoints P p)

abbrev point : (atlas P p).Obj ≃ₜ S.C := Pull.point (onPoints P p)

abbrev proj := Pull.proj (onPoints P p)

theorem proj_point (x : (atlas P p).Obj) :
    P.point ((proj P p).base.obj x) = p.map (point P p x) := rfl

abbrev raw {x y : (atlas P p).Obj} (g : x ⟶ y) : P.R.C :=
  P.raw ((proj P p).base.map g)

theorem raw_s {x y : (atlas P p).Obj} (g : x ⟶ y) :
    P.s.map (raw P p g) = p.map (point P p x) := P.raw_s _

theorem raw_t {x y : (atlas P p).Obj} (g : x ⟶ y) :
    P.t.map (raw P p g) = p.map (point P p y) := P.raw_t _

def arrow {x y : (atlas P p).Obj} (r : P.R.C) (h : P.s.map r = p.map (point P p x))
    (k : P.t.map r = p.map (point P p y)) : x ⟶ y :=
  P.arrow (x := (proj P p).base.obj x) (y := (proj P p).base.obj y) r h k

theorem arrow_raw {x y : (atlas P p).Obj} (g : x ⟶ y) :
    arrow P p (raw P p g) (raw_s P p g) (raw_t P p g) = g := rfl

theorem small (x : P.atlas.Obj) (V : Set P.atlas.Obj) (h : V ∈ 𝓝 x) :
    ∃ U : Set P.atlas.Obj, x ∈ U ∧ IsOpen U ∧ SimplyConnectedSpace U ∧ U ⊆ V :=
  P.objects.exists_simple P.point x h

theorem locally : LocallyPathConnectedSpace P.atlas.Obj := by
  refine ⟨fun x => ⟨fun V => ?_⟩⟩
  constructor
  · intro h
    obtain ⟨U,m,o,s,t⟩ := small P x V h
    exact ⟨U,⟨o.mem_nhds m,(isPathConnected_iff_pathConnectedSpace).mpr inferInstance⟩,t⟩
  · rintro ⟨U,⟨h,_⟩,t⟩
    exact mem_of_superset h t

theorem induced_arrows : (proj P p).InducedArrows := Pull.induced_arrows _

theorem continuous_iff {T : Type} [TopologicalSpace T]
    (g : T → Orbifold.Arrow (atlas P p).Obj) :
    Continuous g ↔ Continuous (fun t => (g t).src) ∧ Continuous (fun t => (g t).tgt) ∧
      Continuous (fun t => (proj P p).onArrow (g t)) :=
  Pull.continuous_iff _ _

theorem continuous_raw_iff {T : Type} [TopologicalSpace T]
    (g : T → Orbifold.Arrow (atlas P p).Obj) :
    Continuous g ↔ Continuous (fun t => point P p (g t).src) ∧
      Continuous (fun t => point P p (g t).tgt) ∧ Continuous (fun t => raw P p (g t).hom) := by
  refine (continuous_iff P p g).trans ?_
  exact and_congr Iff.rfl (and_congr Iff.rfl
    (P.continuous_arrows (fun t => (proj P p).onArrow (g t))))

variable (hS : Smooth S P.dim) (hp : Etale p) (onto : Function.Surjective p.map)

include onto in
theorem surjective : Function.Surjective (proj P p).base.obj := by
  intro x
  obtain ⟨y,h⟩ := onto (P.point x)
  exact ⟨(point P p).symm y,P.point.injective h⟩

include hS hp in
theorem local_homeomorph : IsLocalHomeomorph (proj P p).base.obj :=
  hp.isLocalHomeomorph hS P.objects

def localRefinement : Orbifold.Atlas.LocalRefinement (atlas P p) P.atlas where
  proj := proj P p
  sections := (proj P p).sections_of_localHomeomorph
    (surjective P p onto) (local_homeomorph P p hS hp) (small P)
  continuous_family := induced_arrows P p

def equivalence : (atlas P p).Orb ≌ P.atlas.Orb :=
  letI := locally P
  (localRefinement P p hS hp onto).equivalence

include hS hp onto in
theorem projection_equivalence : (proj P p).induced.IsEquivalence :=
  inferInstanceAs (equivalence P p hS hp onto).functor.IsEquivalence

theorem equivalence_functor :
    (equivalence P p hS hp onto).functor = (proj P p).induced := rfl

end LeanK6.Divisibility.Algebraic.Fibered.RefineAtlas
end

