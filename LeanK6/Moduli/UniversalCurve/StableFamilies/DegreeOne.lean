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

public import LeanK6.Moduli.UniversalCurve.LineBundles.LineSelection
public import LeanK6.Moduli.UniversalCurve.StableFamilies.ClassicalCharts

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
variable {K : Type} [Field K] [Algebra ℂ K] [IsAlgClosed K]
variable {t : space (spec K) ⟶ B} {d : Data m K} (D : PresentedFiber p t d)

def DegreeOne : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra ℂ K] (t : space (spec K) ⟶ B),
    ∃ L : TestLines p t m, L.Splits C

include hm in
theorem admissible (h : DegreeOne C) : Admissible C := by
  intro K _ _ _ t
  obtain ⟨d,e⟩ := trivialize (C.comparison.base t)
  obtain ⟨L,u⟩ := h K t
  exact ⟨d,e.symm,L.presentation C hm d e.symm u⟩

variable [Flat p.left] [LocallyOfFinitePresentation p.left] [IsProper p.left]
variable (h : DegreeOne C)

def identify : A ≅ Pull.curve hm (C.comparison.classifier hm) :=
  isomorphism C hm (admissible C hm h)

theorem identify_over :
    (identify C hm h).hom ≫ Pull.π hm (C.comparison.classifier hm) = p :=
  over C hm (admissible C hm h)

theorem identify_marks (sec : ∀ i, s i ≫ p = 𝟙 B) (i : Option (Fin m)) :
    s i ≫ (identify C hm h).hom = Pull.mark hm (C.comparison.classifier hm) i :=
  markings C hm (admissible C hm h) sec i

end Classification

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
