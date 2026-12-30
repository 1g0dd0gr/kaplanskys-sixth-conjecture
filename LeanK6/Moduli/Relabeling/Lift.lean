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

public import LeanK6.Moduli.RootStacks.AnalyticComparison.ClutchFrame

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.LabelAction
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open LeanK6.Divisibility Algebraic RootComparison.Etale RootComparison.Etale.Clutching
open scoped Classical

variable {S T U V : Site}

structure Action (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] where
  app : ∀ S : Site, Framed m r S ⥤ Framed m r S
  pull : ∀ {S T : Site} (f : T ⟶ S) (x : Framed m r S),
    ((app S).obj x).pull f = (app T).obj (x.pull f)
  natural : ∀ {S T : Site} (f : T ⟶ S) {x y : Framed m r S} (a : x ⟶ y),
    Framed.res f ((app S).map a) ≫ eqToHom (pull f y) =
      eqToHom (pull f x) ≫ (app T).map (Framed.res f a)

end LeanK6.Divisibility.RootAlgebra.LabelAction
end

