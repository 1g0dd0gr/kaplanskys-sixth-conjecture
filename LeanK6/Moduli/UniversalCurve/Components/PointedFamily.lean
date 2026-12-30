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

public import LeanK6.Moduli.UniversalCurve.StableFamilies.DegreeCriterion
public import LeanK6.Moduli.UniversalCurve.Contractions.ContractionEquivalence

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 4600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open scoped Classical

open Algebraic
open Moduli Moduli.Tree CategoryTheory CategoryTheory.Limits Opposite Algebraic.Fibered

namespace Models
open Universal AlgebraicGeometry


structure Pointed (m : ℕ) (B : SchemeOver) where
  A : SchemeOver
  p : A ⟶ B
  s : Option (Fin m) → (B ⟶ A)
  isSection : ∀ i, s i ≫ p = 𝟙 B
  [flat : Flat p.left]
  [lfp : LocallyOfFinitePresentation p.left]
  [proper : IsProper p.left]
  axes : Contraction.System p s
  degree : Classification.DegreeOne axes

attribute [instance] Pointed.flat Pointed.lfp Pointed.proper

namespace Pointed

variable {m : ℕ} {B B' B'' : SchemeOver}

variable (X : Pointed m B) (hm : 2 ≤ m)

def base : B ⟶ M m := X.axes.comparison.classifier hm

def total : X.A ⟶ C m := X.axes.comparison.universal hm

theorem square : X.p ≫ X.base hm = X.total hm ≫ Models.projection hm :=
  X.axes.comparison.square hm

theorem cartesian : IsPullback X.p (X.total hm) (X.base hm) (Models.projection hm) :=
  (Classification.degreeOne_iff X.axes hm).mp X.degree

theorem marked (i : Option (Fin m)) : X.s i ≫ X.total hm = X.base hm ≫ Models.marking hm i := by
  have h := X.axes.comparison.marks hm X.s X.isSection (X.axes.marked (X.isSection none)) i
  rw [total, ← X.axes.comparison.total, ← Category.assoc, h, Pull.mark_total]
  rfl

structure Map (X : Pointed m B) (Y : Pointed m B') (f : B ⟶ B') where
  hom : X.A ⟶ Y.A
  over : hom ≫ Y.p = X.p ≫ f
  marks : ∀ i, X.s i ≫ hom = f ≫ Y.s i
  compatible : X.axes.Compatible Y.axes hom

variable {X} {Y : Pointed m B'} {f : B ⟶ B'}

theorem Map.base_eq (u : Map X Y f) : X.base hm = f ≫ Y.base hm := by
  apply over_test
  intro S t
  apply (classify hm S).injective
  rw [base,base,← Category.assoc t f,X.axes.comparison.base_test,Y.axes.comparison.base_test]
  exact Contraction.System.Compatible.base (C:=X.axes) (C':=Y.axes) u.compatible (u.marks none) t

theorem Map.total_eq (u : Map X Y f) : X.total hm = u.hom ≫ Y.total hm :=
  (Contraction.System.compatible_universal X.axes Y.axes hm _).mp u.compatible

end Pointed

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
