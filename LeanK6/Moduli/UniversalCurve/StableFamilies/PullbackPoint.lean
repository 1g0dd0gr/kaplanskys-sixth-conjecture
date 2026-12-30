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

public import LeanK6.Moduli.UniversalCurve.LineBundles.LineCover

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

theorem split_pullback
    (f g : B ⟶ A) (l r : A ⟶ B) (p : A ⟶ D)
    (q : B ⟶ D) (u v : D ⟶ B)
    (h : u ≫ f = v ≫ g)
    (f₀ : f ≫ p = q) (g₀ : g ≫ p = q) (u₀ : u ≫ q = 𝟙 D)
    (fl : f ≫ l = 𝟙 B) (gr : g ≫ r = 𝟙 B)
    (fr : f ≫ r = q ≫ v) (gl : g ≫ l = q ≫ u) :
    IsPullback u v f g := by
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk h (fun s => s.fst ≫ q) ?_ ?_ ?_)
  · intro s
    rw [← f₀,← Category.assoc,s.condition,Category.assoc s.snd,g₀,
      Category.assoc,← gl,← Category.assoc,← s.condition,Category.assoc,fl,Category.comp_id]
  · intro s
    rw [Category.assoc,← fr,← Category.assoc,s.condition,Category.assoc,gr,Category.comp_id]
  · intro s w e _
    rw [← e,Category.assoc,u₀,Category.comp_id]

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
