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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.Independence
public import LeanK6.Moduli.Stacks.Orbifolds.Identify

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic.Fibered
open CategoryTheory
open scoped CategoryTheory.Prod Classical
set_option synthInstance.maxSize 7000

universe u v

namespace Stack

variable {A D Z : Stack.{u,v}} (f : Map A D Z)

open Orbifold

variable {D₁ : Stack.{u,v}} (g : Map A D₁ Z)
    (E : LocalSystem Z.Orb) (ss : E.Semisimple) (ω : Z.OneForm E) (a : E.H)
    (ha : ω = Z.dm.harmonic E ss a)
    {d d' : D.Orb} (γ : d ⟶ d') {e : D₁.Orb}
    {σ : Z.Orb ⥤ Z.Orb} (α : slice f d' ⟶ slice g e ⋙ σ)
    (P : (E.pull σ).Flat E) (hP : P.pushH (E.pullH σ a) = a)

include ha hP

theorem identify :
    pullback g E ω e =
      A.dm.transport (E.identify α P) (A.dm.transport (parallel f E γ) (pullback f E ω d)) := by
  rw [← lemma_4_1 f E ss ω ⟨a,ha⟩ γ]
  have h := A.dm.coefficients.transport E a
    (semisimple f E ss d') (semisimple g E ss e)
    ((present f).canonical E ss a d') ((present g).canonical E ss a e)
    (E.identify α P) (E.identify_class α P a hP)
  unfold pullback
  rw [ha,(present g).pullback_harmonic,(present f).pullback_harmonic,h]
  rfl

theorem identify_at (i : A.geo.I) (x : (A.part i).atlas.Orb) (v : (A.part i).V) :
    let y := (A.dm.includePart i).obj x
    pullback g E ω e i x v =
      P.app ((slice g e).obj y) (E.parallel (α.app y)
        (E.parallel ((trajectory f γ).app y) (pullback f E ω d i x v))) := by
  rw [identify f g E ss ω a ha γ α P hP]
  rfl


end Stack

end LeanK6.Divisibility.Algebraic.Fibered
end
