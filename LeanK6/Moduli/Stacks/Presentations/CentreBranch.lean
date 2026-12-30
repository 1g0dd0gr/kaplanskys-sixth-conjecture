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

public import LeanK6.Moduli.Stacks.Presentations.GermJet

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic.Morphism
open CategoryTheory Orbifold Uniformization ChartMaps Topology Filter Set
open scoped Classical ContDiff CategoryTheory.Prod
attribute [local instance] InnerProductSpace.complexToReal
set_option synthInstance.maxSize 7200
set_option maxHeartbeats 1400000

open Formal

variable {A D Z : Presentation} (f : Morphism A D Z)
    (kA : ClosedHermitianForm A) (kD : ClosedHermitianForm D) (kZ : ClosedHermitianForm Z) (x : A.Obj) (d : D.Obj)

theorem at_identity {B : Type} [Category.{0} B] {x y : B}
    (P : ∀ z : B, (x ⟶ z) → Prop) (e : x = y) (h : P y (eqToHom e)) : P x (𝟙 _) := by
  subst y
  exact h

def centreBranch (g : f.LocalGerm kA kZ x d) (h : g.Anchored) :
    Normal.Branch kA.normal kZ.normal (f.fiber kA kD (D.atlas.vertex d)) (A.atlas.vertex x) where
  point := Z.atlas.vertex (f.value x d)
  arrow := 𝟙 _
  φ := g.φ
  centre := g.centred
  hol := g.hol
  nearby := by
    let := locally kA.normal
    let := locally kD.normal
    let b := f.fiber kA kD (D.atlas.vertex d)
    let Q (y : Z.atlas.Orb) (a : b.obj (A.atlas.vertex x) ⟶ y) :=
      ∀ᶠ z in 𝓝 0,
        ∃ p : Z.atlas.point (b.obj (A.atlas.vertex (kA.normal.c x z))) ⟶ kZ.normal.coord y (g.φ z),
          b.map (kA.normal.leg (A.atlas.vertex x) z) ≫ Z.atlas.jump p = a ≫ kZ.normal.leg y (g.φ z)
    have proof : Q g.y g.initial := g.branch.nearby
    rw [g.centred_initial h] at proof
    exact at_identity Q h.target.symm proof

end LeanK6.Divisibility.Algebraic.Morphism
end
