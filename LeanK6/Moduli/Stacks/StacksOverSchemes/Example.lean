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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.ExampleGeometry
public import LeanK6.Moduli.Stacks.StacksOverSchemes.Lemma41

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic.Fibered.Example
open CategoryTheory
set_option synthInstance.maxSize 7000

open Orbifold LeanK6.PeriodMaps

def project (A D : Stack.{0,0}) : Stack.Map A D stack :=
  terminalMap (Diagram.product A.X.F D.X.F)

theorem hasMap : ∃ A : Stack.{0,0}, Nonempty A.Orb ∧ Nonempty (Stack.Map A A A) :=
  ⟨stack,⟨stack.dm.atlas.vertex ⟨(),chart.presentation.point.symm pointC⟩⟩,⟨map⟩⟩

def base : stack.Orb := stack.dm.atlas.vertex ⟨(),chart.presentation.point.symm pointC⟩

def line : LocalSystem stack.Orb where
  fiber _ := ℂ
  T _ := LinearMap.id
  id _ _ := rfl
  comp _ _ _ := rfl

theorem semisimple : line.Semisimple :=
  fun _ => Harmonic.semisimple_scalar

def omega : stack.OneForm line := stack.dm.harmonic line semisimple 0

theorem canonical : stack.Canonical line semisimple omega := ⟨0,rfl⟩

theorem lemma_4_1 {x y : stack.Orb} (γ : x ⟶ y) :
    Stack.pullback (A := stack) (D := stack) (Z := stack) map line omega y =
      stack.dm.transport (Stack.parallel (A := stack) (D := stack) (Z := stack) map line γ)
        (Stack.pullback (A := stack) (D := stack) (Z := stack) map line omega x) :=
  Stack.lemma_4_1 (A := stack) (D := stack) (Z := stack) map line semisimple omega canonical γ

theorem at_base :
    Stack.pullback (A := stack) (D := stack) (Z := stack) map line omega base =
      stack.dm.transport (Stack.parallel (A := stack) (D := stack) (Z := stack) map line (𝟙 base))
        (Stack.pullback (A := stack) (D := stack) (Z := stack) map line omega base) :=
  lemma_4_1 (𝟙 base)

end LeanK6.Divisibility.Algebraic.Fibered.Example
end
