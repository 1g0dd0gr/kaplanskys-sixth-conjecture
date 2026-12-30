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

public import LeanK6.Moduli.Stacks.Uniformization.Comparison

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Uniformization
open CategoryTheory Orbifold
open LeanK6.PeriodMaps.Harmonic

universe u v r s p q w
variable {X : Type u} [Groupoid.{v} X] {Z : Type r} [Groupoid.{s} Z]

structure Model (X : Type u) [Groupoid.{v} X] where
  I : Type
  chart : I → Orbifold.Atlas
  normal : ∀ i, Normal (chart i)
  proj : ∀ i, (chart i).Orb ⥤ X
  full : ∀ i, (proj i).Full
  covers : ∀ x : X, ∃ i, ∃ u, Nonempty ((proj i).obj u ⟶ x)

namespace Model
variable (A : Model X) (B : Model Z)

structure Lift (f : X ⥤ Z) (i : A.I) where
  target : B.I
  map : (A.chart i).Orb ⥤ (B.chart target).Orb
  analytic : (A.normal i).Analytic (B.normal target) map
  square : map ⋙ B.proj target ⟶ A.proj i ⋙ f

abbrev Section (E : LocalSystem X) := ∀ i, (A.normal i).Section (E.pull (A.proj i))

abbrev Slice (f : X ⥤ Z) := ∀ i, A.Lift B f i

end Model

end LeanK6.Divisibility.Uniformization
end
