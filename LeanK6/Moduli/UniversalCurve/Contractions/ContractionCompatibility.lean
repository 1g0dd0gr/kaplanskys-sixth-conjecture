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

public import LeanK6.Moduli.UniversalCurve.Contractions.ContractionGeometric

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

variable {A' B' : SchemeOver} {p' : A' ⟶ B'} {s' : Option (Fin m) → (B' ⟶ A')}
variable {C : System p s} {C' : System p' s'} {a : A ⟶ A'}

theorem Axis.LocalLink.relation {R : Type} [CommRing R] {D E : Distance m}
    {x : Axis R D} {y : Axis R E} {u v : Homogeneous R}
    (h : x.LocalLink y u v) : x.LocalRelation y := by
  intro k i j e
  apply h i j
  intro S _ f g
  exact e f (g.related.atPoint k)

namespace System

def Compatible (C : System p s) (C' : System p' s') (a : A ⟶ A') : Prop :=
  ∀ {X : Site} {u : space X ⟶ A} {D : Distance m} {x y : Axis X.unop D}
    {t w : Homogeneous X.unop}, C.allows u x t → C'.allows (u ≫ a) y w →
      x.LocalLink y t w

namespace Compatible

theorem at_test (h : C.Compatible C' a) {u : space X ⟶ A} {v : space X ⟶ A'}
    (x : C.Selection u) (y : C'.Selection v) (e : u ≫ a = v) (D : Distance m) :
    (x.axis D).LocalLink (y.axis D) (x.val D) (y.val D) := by
  subst v
  exact h (x.ok D) (y.ok D)

theorem moving (h : C.Compatible C' a) (u : space X ⟶ A) :
    C.comparison.moving u = C'.comparison.moving (u ≫ a) := by
  apply (Motion.eq_iff (C.motion u) (C'.motion (u ≫ a))).mpr
  apply (Motion.rel_iff _ _).mpr
  constructor
  · intro Y f i j
    let x := C.selection u f i
    let y := C'.selection (u ≫ a) f j
    exact x.grid.rel y.grid (fun D => (h.at_test x y (Category.assoc _ _ _) D).relation.unique)
  intro Y f i j
  let x := C.selection u f i
  let y := C'.selection (u ≫ a) f j
  exact x.extra.match_of_agree y.extra (fun D => (h.at_test x y (Category.assoc _ _ _) D).unique)

theorem base (h : C.Compatible C' a) {b : B ⟶ B'}
    (e : s none ≫ a = b ≫ s' none) (u : space X ⟶ B) :
    C.comparison.base u = C'.comparison.base (u ≫ b) := by
  have g := h.moving (u ≫ s none)
  rw [Category.assoc,e,← Category.assoc] at g
  exact congrArg Universal.projection g

end Compatible

end System

end Contraction

end LeanK6.Divisibility.RootAlgebra.Ratios
end
