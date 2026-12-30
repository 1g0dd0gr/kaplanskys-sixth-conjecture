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

public import LeanK6.Moduli.UniversalCurve.Components.PointedNatural
public import LeanK6.Moduli.UniversalCurve.CoverCohomology.Family
public import LeanK6.Moduli.UniversalCurve.StableFamilies.CurveCoordinates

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

variable {A B : SchemeOver} {m : ℕ} (hm : 2 ≤ m)
variable {p : A ⟶ B} {s : Option (Fin m) → (B ⟶ A)}

open Contraction
variable (G : TreeAtlas p s)
variable [Flat p.left] [LocallyOfFinitePresentation p.left] [IsProper p.left]
variable (h : G.Fibers) (sec : ∀ i, s i ≫ p = 𝟙 B)

def ofAtlas : Pointed m B where
  A := A
  p := p
  s := s
  isSection := sec
  flat := inferInstance
  proper := inferInstance
  lfp := inferInstance
  axes := G.geometric.system
  degree := G.degree_one h

include G h sec in
theorem ofAtlas_stable : StableFamily hm p s :=
  (ofAtlas G h sec).stable hm

include hm in
theorem ofAtlas_natural (H : TreeAtlas p s) (k : H.Fibers)
    (l : G.geometric.CommonRefinement H.geometric (𝟙 A)) :
    Nonempty (ofAtlas G h sec ≅ ofAtlas H k sec) :=
  (Pointed.iso_iff hm).mpr (G.classifier_eq hm H l)

theorem ofAtlas_represented :
    ∃! x : B ⟶ M m, Nonempty (ofAtlas G h sec ≅ Pointed.family hm x) :=
  Pointed.unique_classification hm _

variable {X Y : Site}

def realized_pull (x : CrossRatios m X) (f : Y ⟶ X) :
    (realized hm x).pull (send f) ≅ realized hm (pull f x) := by
  apply Pointed.isoOfEq hm
  rw [Pointed.pull_base,realized_base,realized_base,lift_natural]

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
