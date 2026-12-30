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

public import LeanK6.Moduli.UniversalCurve.StableFamilies.StableFamily
public import LeanK6.Moduli.UniversalCurve.StableFamilies.DegreeCriterion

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

variable (sec : ∀ i, s i ≫ p = 𝟙 B)
variable [Flat p.left] [LocallyOfFinitePresentation p.left] [IsProper p.left]

include sec in
theorem stable (h : DegreeOne C) : StableFamily hm p s :=
  StableFamily.of_cartesian hm sec (C.comparison.classifier hm)
    (C.comparison.universal hm) ((degreeOne_iff C hm).mp h) (by
      intro i
      apply over_test
      intro X v
      apply (sections hm X).injective
      rw [← Category.assoc,Comparison.moving_test,C.marked (sec none) i,
        ← Category.assoc,Models.marked,Comparison.base_test])

end Classification

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
