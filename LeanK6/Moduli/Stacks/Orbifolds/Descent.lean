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

public import LeanK6.Moduli.Stacks.Orbifolds.Atlas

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

namespace Atlas

structure Descent (A : Atlas) (B : Type u) [Category.{v} B] where
  obj : A.Obj → B
  segment : ∀ {x y : A.Obj}, Path.Homotopic.Quotient x y → (obj x ⟶ obj y)
  jump : ∀ {x y : A.Obj}, (x ⟶ y) → (obj x ⟶ obj y)
  segment_refl : ∀ x, segment (.refl x) = 𝟙 (obj x)
  segment_trans : ∀ {x y z : A.Obj} (p : Path.Homotopic.Quotient x y)
    (q : Path.Homotopic.Quotient y z), segment (p.trans q) = segment p ≫ segment q
  jump_id : ∀ x, jump (𝟙 x) = 𝟙 (obj x)
  jump_comp : ∀ {x y z : A.Obj} (g : x ⟶ y) (h : y ⟶ z), jump (g ≫ h) = jump g ≫ jump h
  square : ∀ {g h : Arrow A.Obj} (p : Path g h), segment ⟦p.map A.source⟧ ≫ jump h.hom =
    jump g.hom ≫ segment ⟦p.map A.target⟧

variable {A : Atlas} {B : Type u} [Category.{v} B]

namespace Descent

variable (d : Descent A B)

def generators : A.Vertex ⥤q B where
  obj x := d.obj x.val
  map p := Sum.elim d.segment d.jump p

theorem walk {x y : A.Obj} (p : Path.Homotopic.Quotient x y) :
    (Paths.lift d.generators).map (A.walk p) = d.segment p :=
  Paths.lift_toPath d.generators (X := ⟨x⟩) (Y := ⟨y⟩) (.inl p)

theorem change {x y : A.Obj} (g : x ⟶ y) :
    (Paths.lift d.generators).map (A.change g) = d.jump g :=
  Paths.lift_toPath d.generators (X := ⟨x⟩) (Y := ⟨y⟩) (.inr g)

def functor : A.Orb ⥤ B :=
  CategoryTheory.Quotient.lift (Relation A) (Paths.lift d.generators) (by
    intro _ _ _ _ h
    cases h with
    | walk_refl x => rw [d.walk,CategoryTheory.Functor.map_id]; exact d.segment_refl x
    | walk_trans p q => rw [d.walk,Functor.map_comp,d.walk,d.walk]; exact d.segment_trans p q
    | change_id x => rw [d.change,CategoryTheory.Functor.map_id]; exact d.jump_id x
    | change_comp g h => rw [d.change,Functor.map_comp,d.change,d.change]; exact d.jump_comp g h
    | square p => rw [Functor.map_comp,Functor.map_comp,d.walk,d.walk,d.change,d.change]; exact d.square p)

theorem map_segment {x y : A.Obj} (p : Path.Homotopic.Quotient x y) :
    d.functor.map (A.segment p) = d.segment p := d.walk p

theorem map_jump {x y : A.Obj} (g : x ⟶ y) : d.functor.map (A.jump g) = d.jump g := d.change g

end Descent

theorem naturality {F G : A.Orb ⥤ B}
    (η : ∀ x : A.Orb, F.obj x ⟶ G.obj x)
    (hseg : ∀ {x y : A.Obj} (p : Path.Homotopic.Quotient x y),
      F.map (A.segment p) ≫ η (A.vertex y) = η (A.vertex x) ≫ G.map (A.segment p))
    (hjmp : ∀ {x y : A.Obj} (g : x ⟶ y),
      F.map (A.jump g) ≫ η (A.vertex y) = η (A.vertex x) ≫ G.map (A.jump g))
    {x y : A.Orb} (p : x ⟶ y) :
    F.map p ≫ η y = η x ≫ G.map p := by
  refine A.induction (fun {x y} p => F.map p ≫ η y = η x ≫ G.map p) hseg hjmp ?_ p
  intro x y z p q hp hq
  rw [F.map_comp,G.map_comp,Category.assoc,hq,← Category.assoc,hp,Category.assoc]

structure Map (A B : Atlas) where
  base : A.Obj ⥤ B.Obj
  objects : Continuous base.obj
  arrows : Continuous (fun g : Arrow A.Obj =>
    (⟨base.obj g.src,base.obj g.tgt,base.map g.hom⟩ : Arrow B.Obj))

namespace Map

variable {B : Atlas} (F : Map A B)

def onPoints : C(A.Obj,B.Obj) := ⟨F.base.obj,F.objects⟩

def descent : Descent A B.Orb where
  obj x := B.vertex (F.base.obj x)
  segment p := B.segment (p.map F.onPoints)
  jump g := B.jump (F.base.map g)
  segment_refl x := B.segment_refl _
  segment_trans p q := by
    rw [← B.segment_trans]
    exact congrArg B.segment ((FundamentalGroupoid.map F.onPoints).map_comp
      (FundamentalGroupoid.fromPath p) (FundamentalGroupoid.fromPath q))
  jump_id x := by rw [F.base.map_id,B.jump_id]
  jump_comp g h := by rw [F.base.map_comp,B.jump_comp]
  square p := B.square (p.map F.arrows)

def induced : A.Orb ⥤ B.Orb := F.descent.functor

theorem map_segment {x y : A.Obj} (p : Path.Homotopic.Quotient x y) :
    F.induced.map (A.segment p) = B.segment (p.map F.onPoints) := F.descent.map_segment p

theorem map_jump {x y : A.Obj} (g : x ⟶ y) :
    F.induced.map (A.jump g) = B.jump (F.base.map g) := F.descent.map_jump g

end Map

end Atlas

end LeanK6.Divisibility.Orbifold
end
