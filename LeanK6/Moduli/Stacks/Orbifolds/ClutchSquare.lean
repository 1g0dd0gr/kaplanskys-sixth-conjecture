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

public import LeanK6.Moduli.Stacks.Orbifolds.ClutchAction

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

open scoped CategoryTheory.Prod

namespace Atlas

theorem Map.square {A B C D : Atlas} (f : Map A C) (g : Map C D) (u : Map A B) (v : Map B D)
    (e : ∀ x, g.base.obj (f.base.obj x) ⟶ v.base.obj (u.base.obj x))
    (c : Continuous (fun x => (⟨_,_,e x⟩ : Arrow D.Obj)))
    (h : ∀ {x y : A.Obj} (a : x ⟶ y),
      g.base.map (f.base.map a) ≫ e y = e x ≫ v.base.map (u.base.map a))
    {x y : A.Orb} (p : x ⟶ y) :
    g.induced.map (f.induced.map p) ≫ D.jump (e (A.point y)) =
      D.jump (e (A.point x)) ≫ v.induced.map (u.induced.map p) := by
  refine naturality (F := f.induced ⋙ g.induced) (G := u.induced ⋙ v.induced)
    (fun z => D.jump (e (A.point z))) ?_ ?_ p
  · intro x y p
    obtain ⟨p,rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
    rw [CategoryTheory.Functor.comp_map,CategoryTheory.Functor.comp_map,
      f.map_segment,u.map_segment,g.map_segment,v.map_segment]
    exact D.square (p.map c)
  · intro x y a
    rw [CategoryTheory.Functor.comp_map,CategoryTheory.Functor.comp_map,
      f.map_jump,u.map_jump,g.map_jump,v.map_jump,← D.jump_comp,← D.jump_comp]
    exact congrArg D.jump (h a)

structure FamilySquare {A D B A' D' B' : Atlas}
    (F : Family A D B) (G : Family A' D' B')
    (α : Map A A') (β : Map D D') (γ : Map B B') where
  app : ∀ x d, γ.base.obj (F.base.obj (x,d)) ⟶ G.base.obj (α.base.obj x,β.base.obj d)
  continuous : Continuous (fun z : A.Obj × D.Obj => (⟨_,_,app z.1 z.2⟩ : Arrow B'.Obj))
  naturality : ∀ {x y : A.Obj} {d e : D.Obj} (g : x ⟶ y) (h : d ⟶ e),
    γ.base.map (F.base.map (g ×ₘ h)) ≫ app y e =
      app x d ≫ G.base.map (α.base.map g ×ₘ β.base.map h)

namespace FamilySquare

variable {A D B A' D' B' : Atlas} {F : Family A D B} {G : Family A' D' B'}
    {α : Map A A'} {β : Map D D'} {γ : Map B B'} (S : FamilySquare F G α β γ)

def component (x : A.Orb) (d : D.Orb) :
    γ.induced.obj (F.induced.obj (x,d)) ⟶ G.induced.obj (α.induced.obj x,β.induced.obj d) :=
  B'.jump (S.app (A.point x) (D.point d))

theorem horizontal (d : D.Orb) {x y : A.Orb} (p : x ⟶ y) :
    γ.induced.map ((F.horizontal d).map p) ≫ S.component y d =
      S.component x d ≫ (G.horizontal (β.induced.obj d)).map (α.induced.map p) := by
  refine Map.square (F.left (D.point d)) γ α (G.left (β.base.obj (D.point d)))
    (fun x => S.app x (D.point d)) (S.continuous.comp
      (continuous_id.prodMk (continuous_const (y := D.point d)))) ?_ p
  intro x y g
  have h := S.naturality g (𝟙 (D.point d))
  rw [β.base.map_id] at h
  exact h

theorem vertical (x : A.Orb) {d e : D.Orb} (q : d ⟶ e) :
    γ.induced.map ((F.vertical x).map q) ≫ S.component x e =
      S.component x d ≫ (G.vertical (α.induced.obj x)).map (β.induced.map q) := by
  refine Map.square (F.right (A.point x)) γ β (G.right (α.base.obj (A.point x)))
    (S.app (A.point x)) (S.continuous.comp
      ((continuous_const (y := A.point x)).prodMk continuous_id)) ?_ q
  intro d e h
  have g := S.naturality (𝟙 (A.point x)) h
  rw [α.base.map_id] at g
  exact g

theorem product {x y : A.Orb} {d e : D.Orb} (p : x ⟶ y) (q : d ⟶ e) :
    γ.induced.map (F.induced.map (p ×ₘ q)) ≫ S.component y e =
      S.component x d ≫ G.induced.map (α.induced.map p ×ₘ β.induced.map q) := by
  change γ.induced.map ((F.horizontal d).map p ≫ (F.vertical y).map q) ≫ S.component y e =
    S.component x d ≫ (G.horizontal (β.induced.obj d)).map (α.induced.map p) ≫
      (G.vertical (α.induced.obj y)).map (β.induced.map q)
  rw [γ.induced.map_comp,Category.assoc,S.vertical,← Category.assoc,S.horizontal,Category.assoc]

def iso : F.induced ⋙ γ.induced ≅ (α.induced.prod β.induced) ⋙ G.induced :=
  NatIso.ofComponents (fun z => asIso (S.component z.1 z.2))
    (fun p => S.product p.1 p.2)

end FamilySquare

end Atlas

end LeanK6.Divisibility.Orbifold
end
