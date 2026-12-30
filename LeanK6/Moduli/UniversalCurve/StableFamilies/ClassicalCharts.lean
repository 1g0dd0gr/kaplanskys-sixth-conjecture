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

public import LeanK6.Moduli.UniversalCurve.StableFamilies.ReadCriterion
public import LeanK6.Moduli.UniversalCurve.Contractions.ContractionRecover

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 110000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open Finset Topology Filter


open CategoryTheory CategoryTheory.Limits Opposite Algebraic.Fibered

namespace Models

variable {X Y Z W : Site} {F : Siteᵒᵖ ⥤ Type 1}


open Universal AlgebraicGeometry

variable {A B D : SchemeOver}

namespace Classification

open Contraction Components

variable {m : ℕ} {p : A ⟶ B} {s : Option (Fin m) → (B ⟶ A)}
variable (C : Contraction.System p s) (hm : 2 ≤ m)
variable [Flat p.left] [LocallyOfFinitePresentation p.left] [IsProper p.left]
variable (h : Admissible C)

def charts (u : space X ⟶ B) : Family m X :=
  C.comparison.family hm ((criterion C).mp h) u

theorem charts_value (u : space X ⟶ B) :
    (charts C hm h u).value = C.comparison.base u :=
  C.comparison.family_value hm ((criterion C).mp h) u

def isomorphism : A ≅ Pull.curve hm (C.comparison.classifier hm) :=
  C.comparison.iso hm ((criterion C).mp h)

theorem over : (isomorphism C hm h).hom ≫ Pull.π hm (C.comparison.classifier hm) = p :=
  C.comparison.iso_base hm ((criterion C).mp h)

theorem markings (sec : ∀ i, s i ≫ p = 𝟙 B) (i : Option (Fin m)) :
    s i ≫ (isomorphism C hm h).hom = Pull.mark hm (C.comparison.classifier hm) i :=
  C.comparison.iso_marked hm ((criterion C).mp h) sec (C.marked (sec none)) i

end Classification

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
