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

public import LeanK6.Moduli.UniversalCurve.StableFamilies.RawClass

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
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

structure Comparison (m : ℕ) (p : A ⟶ B) where
  base : ∀ {X : Site}, (space X ⟶ B) → CrossRatios m X
  moving : ∀ {X : Site}, (space X ⟶ A) → Universal.Sections m X
  base_pull : ∀ {X Y : Site} (u : space X ⟶ B) (f : Y ⟶ X),
    base (send f ≫ u) = pull f (base u)
  moving_pull : ∀ {X Y : Site} (u : space X ⟶ A) (f : Y ⟶ X),
    moving (send f ≫ u) = Universal.restrict f (moving u)
  forget : ∀ {X : Site} (u : space X ⟶ A),
    Universal.projection (moving u) = base (u ≫ p)

namespace Comparison
variable {m : ℕ} {p : A ⟶ B} (R : Comparison m p)

def Marked (s : Option (Fin m) → (B ⟶ A)) : Prop :=
  ∀ (i : Option (Fin m)) {X : Site} (u : space X ⟶ B),
    R.moving (u ≫ s i) = Universal.mark i (R.base u)

end Comparison

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
