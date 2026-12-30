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

public import LeanK6.Moduli.RootStacks.AnalyticComparison.ClutchProjection
public import LeanK6.Moduli.RootStacks.AnalyticComparison.ClutchSew
public import LeanK6.Moduli.Stacks.StacksOverSchemes.Lemma41
public import Mathlib.CategoryTheory.Functor.Currying

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootComparison.Etale
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open scoped Classical

variable {S T U V : Site}

open Algebraic RootAlgebra

namespace Clutching
variable {m r : ℕ} [Fact (2 ≤ m)] [NeZero r]

open LeanK6.PeriodMaps.Spheres
variable {t s n a : ℕ} [Fact (2 ≤ t)] [Fact (2 ≤ s)] [Fact (2 ≤ n)]
  (J : Join t s n a)

open RootMetric
open scoped CategoryTheory.Prod

def algebraic (r : ℕ) [NeZero r] : Stack.Map (curves t r) (curves s r) (curves n r) :=
  (rule J r).morphism

abbrev kahlerMap (r : ℕ) [NeZero r] :
    PositiveFormStack.Map (metricStack t r) (metricStack s r) (metricStack n r) :=
  algebraic J r

abbrev localModel (r : ℕ) [NeZero r] :=
  (Stack.present (algebraic J r)).alg () ()

def total (r : ℕ) [NeZero r] :
    (curves t r).Orb × (curves s r).Orb ⥤ (curves n r).Orb :=
  CategoryTheory.Functor.uncurry.obj (Stack.present (algebraic J r)).family.flip

theorem total_obj (x : (curves t r).Orb) (y : (curves s r).Orb) :
    (total J r).obj (x,y) = (Stack.slice (algebraic J r) y).obj x := rfl

theorem total_map {x x' : (curves t r).Orb} {y y' : (curves s r).Orb}
    (p : x ⟶ x') (q : y ⟶ y') :
    (total J r).map (p ×ₘ q) = (Stack.slice (algebraic J r) y).map p ≫
      (Stack.trajectory (algebraic J r) q).app x' := rfl

end Clutching

end LeanK6.Divisibility.RootComparison.Etale
end
