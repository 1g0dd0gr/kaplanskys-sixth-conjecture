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

public import LeanK6.Moduli.Stacks.Orbifolds.Space
public import Mathlib.CategoryTheory.PathCategory.Basic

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

structure Arrow (X : Type) [Groupoid.{0} X] where
  src : X
  tgt : X
  hom : src ⟶ tgt

structure Atlas where
  Obj : Type
  [groupoid : Groupoid.{0} Obj]
  [objects : TopologicalSpace Obj]
  [arrows : TopologicalSpace (Arrow Obj)]
  source : Continuous (Arrow.src (X := Obj))
  target : Continuous (Arrow.tgt (X := Obj))
  unit : Continuous (fun x : Obj => (⟨x,x,𝟙 x⟩ : Arrow Obj))

attribute [instance] Atlas.groupoid Atlas.objects Atlas.arrows

namespace Atlas

variable (A : Atlas)

structure Vertex (A : Atlas) where
  val : A.Obj

instance : Quiver.{0} (Vertex A) where
  Hom x y := Path.Homotopic.Quotient x.val y.val ⊕ (x.val ⟶ y.val)

def start (x : A.Obj) : Paths (Vertex A) := (Paths.of (Vertex A)).obj ⟨x⟩

def walk {x y : A.Obj} (p : Path.Homotopic.Quotient x y) : A.start x ⟶ A.start y :=
  (Paths.of (Vertex A)).map (X := ⟨x⟩) (Y := ⟨y⟩) (.inl p)

def change {x y : A.Obj} (u : x ⟶ y) : A.start x ⟶ A.start y :=
  (Paths.of (Vertex A)).map (X := ⟨x⟩) (Y := ⟨y⟩) (.inr u)

inductive Relation (A : Atlas) : HomRel (Paths (Vertex A))
  | walk_refl (x : A.Obj) : Relation A (A.walk (.refl x)) (𝟙 (A.start x))
  | walk_trans {x y z : A.Obj} (p : Path.Homotopic.Quotient x y) (q : Path.Homotopic.Quotient y z) :
      Relation A (A.walk (p.trans q)) (A.walk p ≫ A.walk q)
  | change_id (x : A.Obj) : Relation A (A.change (𝟙 x)) (𝟙 (A.start x))
  | change_comp {x y z : A.Obj} (g : x ⟶ y) (h : y ⟶ z) :
      Relation A (A.change (g ≫ h)) (A.change g ≫ A.change h)
  | square {g h : Arrow A.Obj} (p : Path g h) :
      Relation A (A.walk ⟦p.map A.source⟧ ≫ A.change h.hom)
        (A.change g.hom ≫ A.walk ⟦p.map A.target⟧)

abbrev Orb (A : Atlas) := CategoryTheory.Quotient (Relation A)

def vertex (x : A.Obj) : A.Orb := (CategoryTheory.Quotient.functor (Relation A)).obj (A.start x)

def point (x : A.Orb) : A.Obj := (show A.Vertex from x.as).val

theorem vertex_point (x : A.Orb) : A.vertex (A.point x) = x := rfl

theorem point_vertex (x : A.Obj) : A.point (A.vertex x) = x := rfl

def chart : FundamentalGroupoid A.Obj ⥤ A.Orb where
  obj x := A.vertex x.as
  map p := (CategoryTheory.Quotient.functor (Relation A)).map (A.walk p)
  map_id x := CategoryTheory.Quotient.sound _ (.walk_refl x.as)
  map_comp p q := CategoryTheory.Quotient.sound _ (.walk_trans p q)

def chartChange : A.Obj ⥤ A.Orb where
  obj x := A.vertex x
  map g := (CategoryTheory.Quotient.functor (Relation A)).map (A.change g)
  map_id x := CategoryTheory.Quotient.sound _ (.change_id x)
  map_comp p q := CategoryTheory.Quotient.sound _ (.change_comp p q)

def segment {x y : A.Obj} (p : Path.Homotopic.Quotient x y) : A.vertex x ⟶ A.vertex y :=
  A.chart.map (FundamentalGroupoid.fromPath p)

def jump {x y : A.Obj} (g : x ⟶ y) : A.vertex x ⟶ A.vertex y := A.chartChange.map g

theorem square {g h : Arrow A.Obj} (p : Path g h) :
    A.segment ⟦p.map A.source⟧ ≫ A.jump h.hom = A.jump g.hom ≫ A.segment ⟦p.map A.target⟧ :=
  CategoryTheory.Quotient.sound (Relation A) (.square p)

theorem segment_refl (x : A.Obj) : A.segment (.refl x) = 𝟙 (A.vertex x) := A.chart.map_id ⟨x⟩

theorem segment_trans {x y z : A.Obj} (p : Path.Homotopic.Quotient x y)
    (q : Path.Homotopic.Quotient y z) :
    A.segment (p.trans q) = A.segment p ≫ A.segment q :=
  A.chart.map_comp (FundamentalGroupoid.fromPath p) (FundamentalGroupoid.fromPath q)

theorem jump_id (x : A.Obj) : A.jump (𝟙 x) = 𝟙 (A.vertex x) := A.chartChange.map_id x

theorem jump_comp {x y z : A.Obj} (g : x ⟶ y) (h : y ⟶ z) :
    A.jump (g ≫ h) = A.jump g ≫ A.jump h := A.chartChange.map_comp g h

theorem induction (P : ∀ {a b : A.Orb}, (a ⟶ b) → Prop)
    (seg : ∀ {x y : A.Obj} (p : Path.Homotopic.Quotient x y), P (A.segment p))
    (jmp : ∀ {x y : A.Obj} (g : x ⟶ y), P (A.jump g))
    (cmp : ∀ {x y z : A.Orb} (p : x ⟶ y) (q : y ⟶ z), P p → P q → P (p ≫ q))
    {a b : A.Orb} (p : a ⟶ b) : P p := by
  refine CategoryTheory.Quotient.induction (Relation A) (P := P) ?_ p
  intro x y f
  let Q := CategoryTheory.Quotient.functor (Relation A)
  refine Paths.induction (fun {_ _} g => P (Q.map g)) ?_ ?_ f
  · intro u
    rw [Q.map_id]
    exact (A.segment_refl u.val) ▸ (seg (.refl u.val))
  · intro u v w g k hg
    rw [Q.map_comp]
    apply cmp _ _ hg
    cases k with
    | inl p => exact seg p
    | inr g => exact jmp g

instance pathGroupoid : Groupoid.{0} A.Orb :=
  Groupoid.ofIsIso (fun p => A.induction (fun {_ _} f => IsIso f)
    (fun p => A.chart.map_isIso (FundamentalGroupoid.fromPath p))
    (fun g => A.chartChange.map_isIso g) (fun _ _ hp hq => by infer_instance) p)

def inertia (x : A.Obj) : (x ⟶ x) →* (A.vertex x ⟶ A.vertex x) :=
  A.chartChange.mapVertexGroup x

end Atlas

end LeanK6.Divisibility.Orbifold
end
