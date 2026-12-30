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

public import LeanK6.Moduli.UniversalCurve.StableFamilies.Screens

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 175000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open CategoryTheory CategoryTheory.Limits Opposite Algebraic.Fibered

namespace Models

open Universal ProjectiveLine

structure Velocity {K : Type} [Field K] [Algebra ℂ K] {A : SchemeOver}
    (F : A ⟶ ProjectiveLine.line (spec K)) where
  value : ∀ {T : Site} (f : T ⟶ spec K) (u : space T ⟶ A) (b : Bool) (z : T.unop),
    u ≫ F = (ofPair f (Universal.parameter b z)).val → T.unop
  natural : ∀ {T S : Site} (f : T ⟶ spec K) (u : space T ⟶ A) (b : Bool) (z : T.unop)
    (h : u ≫ F = (ofPair f (Universal.parameter b z)).val) (g : S ⟶ T)
    (k : (send g ≫ u) ≫ F = (ofPair (g ≫ f) (Universal.parameter b (g.unop.hom z))).val),
    value (g ≫ f) (send g ≫ u) b (g.unop.hom z) k = g.unop.hom (value f u b z h)
  reciprocal : ∀ (u : space (spec K) ⟶ A) (x y : K), x * y = 1 →
    ∀ (hx : u ≫ F = (ofPair (𝟙 (spec K)) (Universal.parameter false x)).val)
      (hy : u ≫ F = (ofPair (𝟙 (spec K)) (Universal.parameter true y)).val),
      value (𝟙 (spec K)) u false x hx + x ^ 2 * value (𝟙 (spec K)) u true y hy = 0

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
