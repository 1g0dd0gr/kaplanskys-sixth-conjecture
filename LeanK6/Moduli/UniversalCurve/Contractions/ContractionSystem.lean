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

public import LeanK6.Moduli.UniversalCurve.Contractions.ContractionMoving
public import LeanK6.Moduli.UniversalCurve.StableFamilies.FamilyComparison

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 8400
set_option maxRecDepth 4700

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open CategoryTheory Opposite Algebraic.Fibered

namespace Contraction

open Models Universal RootComparison.Etale

variable {A B : SchemeOver} {m : ℕ} {X Y Z : Site}
variable {p : A ⟶ B} {s : Option (Fin m) → (B ⟶ A)}

structure System (p : A ⟶ B) (s : Option (Fin m) → (B ⟶ A)) where
  allows : ∀ {X : Site} (_ : space X ⟶ A) {D : Distance m},
    Axis X.unop D → Homogeneous X.unop → Prop
  pull : ∀ {X Y : Site} {u : space X ⟶ A} {D : Distance m} {x : Axis X.unop D}
    {t : Homogeneous X.unop}, allows u x t → ∀ f : Y ⟶ X,
      allows (send f ≫ u) (x.push f.unop.hom.toRingHom) (t.push f.unop.hom.toRingHom)
  mark : ∀ {X : Site} {u : space X ⟶ A} {D : Distance m} {x : Axis X.unop D}
    {t : Homogeneous X.unop}, allows u x t → ∀ i,
      allows (u ≫ p ≫ s i) x (x.val i)
  linked : ∀ {X : Site} {u : space X ⟶ A} {D E : Distance m}
    {x : Axis X.unop D} {y : Axis X.unop E} {t w : Homogeneous X.unop},
    allows u x t → allows u y w → x.LocalLink y t w
  enough : ∀ {X : Site} (u : space X ⟶ A), ∃ P : Sieve X, P ∈ etaleTopology X ∧
    ∀ {Y : Site} (f : Y ⟶ X), P f → ∀ D : Distance m,
      ∃ (x : Axis Y.unop D) (t : Homogeneous Y.unop), allows (send f ≫ u) x t

namespace System

variable (C : System p s)

structure Selection (u : space X ⟶ A) where
  axis : ∀ D : Distance m, Axis X.unop D
  val : Distance m → Homogeneous X.unop
  ok : ∀ D, C.allows u (axis D) (val D)

namespace Selection

variable {C} {u : space X ⟶ A} {v : space Y ⟶ A}

def grid (a : C.Selection u) : Grid m X.unop where
  axis := a.axis
  common D E i := C.linked (C.mark (a.ok D) i) (C.mark (a.ok E) i)

def extra (a : C.Selection u) : a.grid.Extra where
  val := a.val
  common D E := C.linked (a.ok D) (a.ok E)

def pull (a : C.Selection u) (f : Y ⟶ X) : C.Selection (send f ≫ u) where
  axis D := (a.axis D).push f.unop.hom.toRingHom
  val D := (a.val D).push f.unop.hom.toRingHom
  ok D := C.pull (a.ok D) f

def mark (a : C.Selection u) (i : Option (Fin m)) : C.Selection (u ≫ p ≫ s i) where
  axis := a.axis
  val D := (a.axis D).val i
  ok D := C.mark (a.ok D) i

theorem agree {w : space X ⟶ A} (a : C.Selection u) (b : C.Selection w) (e : u = w)
    (D : Distance m) : (a.val D).Agree (b.val D) := by
  subst w
  exact (C.linked (a.ok D) (b.ok D)).unique

theorem rel {w : space X ⟶ A} (a : C.Selection u) (b : C.Selection w) (e : u = w) :
    a.grid.data.Rel b.grid.data :=
  a.grid.rel b.grid (fun D i => (a.mark i).agree (b.mark i) (by rw [e]) D)

theorem transport (a : C.Selection u) (b : C.Selection v) (f : Y ⟶ X)
    (e : send f ≫ u = v) :
    (a.grid.data.push f.unop.hom.toRingHom).Rel b.grid.data :=
  a.grid.transport b.grid f.unop.hom.toRingHom
    (fun D i => ((a.pull f).mark i).agree (b.mark i) (by rw [e]) D)

theorem change (a : C.Selection u) (b : C.Selection v) (f : Y ⟶ X)
    (e : send f ≫ u = v) :
    (a.extra.moving.push f.unop.hom.toRingHom).Match b.extra.moving :=
  a.extra.transport b.extra f.unop.hom.toRingHom ((a.pull f).agree b e)

end Selection

end System

end Contraction

end LeanK6.Divisibility.RootAlgebra.Ratios
end
