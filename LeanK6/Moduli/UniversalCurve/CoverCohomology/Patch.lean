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

public import LeanK6.Moduli.UniversalCurve.CoverCohomology.Projected
public import LeanK6.Moduli.UniversalCurve.Contractions.ContractionGeometric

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

namespace Contraction


open LeanK6.Divisibility.Algebraic
open Moduli Moduli.Tree
open CategoryTheory Opposite Algebraic.Fibered
open Models Universal RootComparison.Etale

variable {A B : SchemeOver} {m : ℕ} {X Y Z : Site}
variable {p : A ⟶ B} {s : Option (Fin m) → (B ⟶ A)}

structure ProjectedPatch (m : ℕ) (R : Type) [CommRing R] extends TwoOpens R where
  family : TreeProjection l r
  marks : Option (Fin m) → (V →ₐ[R] R)

namespace ProjectedPatch

variable {R : Type} [CommRing R] (D : ProjectedPatch m R)

abbrev Point := Evaluation R D.U D.V

def read (a : D.Point) : Patch m R where
  U := D.U
  V := D.V
  W := D.W
  l := D.l
  r := D.r
  acyclic := D.family.acyclic (D.marks none)
  marks := D.marks
  point := a

def atBase : Patch m R := D.read (.inr (D.marks none))

end ProjectedPatch

structure Projected (p : A ⟶ B) (s : Option (Fin m) → (B ⟶ A)) (X : Site) where
  base : space X ⟶ B
  data : ProjectedPatch m X.unop
  pole : Pole data.l
  near : space (relativeSpec X data.U) ⟶ A
  away : space (relativeSpec X data.V) ⟶ A
  near_over : near ≫ p = send (structureArrow X data.U) ≫ base
  away_over : away ≫ p = send (structureArrow X data.V) ≫ base
  overlap : send (overlapMap _ _ data.l) ≫ near = send (overlapMap _ _ data.r) ≫ away
  marks : ∀ i, send (evaluateMark _ (data.marks i)) ≫ away = base ≫ s i

namespace Projected

variable (J : Projected p s X)

def read : Presentation p s X where
  base := J.base
  patch := J.data.atBase
  pole := J.pole
  near := J.near
  away := J.away
  near_over := J.near_over
  away_over := J.away_over
  overlap := J.overlap
  marks := J.marks

end Projected

end Contraction
end LeanK6.Divisibility.RootAlgebra.Ratios
end
