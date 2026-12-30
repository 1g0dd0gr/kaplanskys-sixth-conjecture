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

public import LeanK6.Moduli.Stacks.Orbifolds.Action

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open LeanK6.PeriodMaps

namespace LeanK6.Divisibility.Orbifold

universe u v w z

open Harmonic

namespace Action

variable (A : Cover) [TopologicalSpace A.space] [SimplyConnectedSpace A.space]

def straight (x y : Chart A) : (atlas A).vertex x ⟶ (atlas A).vertex y :=
  (atlas A).segment ⟦PathConnectedSpace.somePath x y⟧

theorem segment_eq {x y : Chart A} (p : Path.Homotopic.Quotient x y) :
    (atlas A).segment p = straight A x y :=
  congrArg (fun q : Path.Homotopic.Quotient x y => (atlas A).segment q)
    (Subsingleton.elim _ _)

theorem straight_id (x : Chart A) : straight A x x = 𝟙 ((atlas A).vertex x) :=
  (segment_eq A (.refl x)).symm.trans ((atlas A).segment_refl x)

theorem straight_comp (x y z : Chart A) :
    straight A x y ≫ straight A y z = straight A x z := by
  unfold straight
  rw [← Atlas.segment_trans]
  exact segment_eq A _

def route (x y : Chart A) (g : A.group) : (atlas A).vertex x ⟶ (atlas A).vertex y :=
  straight A x (shift A g y) ≫ (atlas A).jump (arrow A g y)

theorem route_jump (x : Chart A) {u y : Chart A} (g : u ⟶ y) :
    route A x y g.val = straight A x u ≫ (atlas A).jump g := by
  cases u with
  | mk u =>
    obtain ⟨g,hg⟩ := g
    change g • y.val = u at hg
    subst u
    rfl

theorem route_one (x y : Chart A) : route A x y 1 = straight A x y := by
  have e := route_jump A x (𝟙 y)
  rw [Atlas.jump_id,Category.comp_id] at e
  exact e

theorem label_route (x y : Chart A) (g : A.group) :
    Point.label ((labels A).map (route A x y g)) = g := by
  unfold route straight
  rw [label_comp,label_segment,label_jump,one_mul]
  rfl

variable [ContinuousConstSMul A.group A.space]

theorem slide (g : A.group) (x y : Chart A) :
    (atlas A).jump (arrow A g x) ≫ straight A x y =
      straight A (shift A g x) (shift A g y) ≫ (atlas A).jump (arrow A g y) := by
  have e := (atlas A).square ((PathConnectedSpace.somePath x y).map (coordinate_continuous A g))
  rw [segment_eq A,segment_eq A] at e
  exact e.symm

theorem route_comp (x y z : Chart A) (g h : A.group) :
    route A x y g ≫ route A y z h = route A x z (g*h) := by
  unfold route
  rw [Category.assoc,← Category.assoc ((atlas A).jump (arrow A g y)),slide A g,
    Category.assoc,← Category.assoc (straight A x _),straight_comp,← Atlas.jump_comp]
  exact (route_jump A x (arrow A g (shift A h z) ≫ arrow A h z)).symm

def toAtlas : Point A ⥤ (atlas A).Orb where
  obj x := (atlas A).vertex ⟨x.lift⟩
  map {x y} p := route A ⟨x.lift⟩ ⟨y.lift⟩ (Point.label p)
  map_id x := (route_one A ⟨x.lift⟩ ⟨x.lift⟩).trans (straight_id A _)
  map_comp {x y z} p q := (route_comp A ⟨x.lift⟩ ⟨y.lift⟩ ⟨z.lift⟩ (Point.label p)
    (Point.label q)).symm

theorem read_route {x y : Point A} (p : x ⟶ y) :
    (labels A).map ((toAtlas A).map p) = p :=
  label_route A ⟨x.lift⟩ ⟨y.lift⟩ (Point.label p)

theorem reconstruct {x y : (atlas A).Orb} (p : x ⟶ y) :
    (toAtlas A).map ((labels A).map p) = p := by
  refine (atlas A).induction (fun {_ _} q => (toAtlas A).map ((labels A).map q) = q) ?_ ?_ ?_ p
  · intro x y p
    change route A x y (Point.label ((labels A).map ((atlas A).segment p))) = _
    rw [label_segment,route_one]
    exact (segment_eq A p).symm
  · intro x y g
    change route A x y (Point.label ((labels A).map ((atlas A).jump g))) = _
    rw [label_jump,route_jump,straight_id,Category.id_comp]
  · intro x y z p q hp hq
    rw [(labels A).map_comp,(toAtlas A).map_comp,hp,hq]

def presentationEquivalence : (atlas A).Orb ≌ Point A where
  functor := labels A
  inverse := toAtlas A
  unitIso := NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro x y p
    change p ≫ 𝟙 y = 𝟙 x ≫ (toAtlas A).map ((labels A).map p)
    rw [Category.comp_id,Category.id_comp,reconstruct])
  counitIso := NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro x y p
    change (labels A).map ((toAtlas A).map p) ≫ 𝟙 y = 𝟙 x ≫ p
    exact (Category.comp_id ((labels A).map ((toAtlas A).map p))).trans
      ((read_route A p).trans (Category.id_comp p).symm))
  functor_unitIso_comp x := by
    change (labels A).map (𝟙 x) ≫ 𝟙 _ = 𝟙 _
    rw [CategoryTheory.Functor.map_id,Category.comp_id]

end Action

end LeanK6.Divisibility.Orbifold
end
