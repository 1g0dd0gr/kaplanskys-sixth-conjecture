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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.UniversalFamily

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic.Fibered
open CategoryTheory LeanK6.Divisibility.Algebraic.Affine
set_option synthInstance.maxSize 7000

universe u v

variable {X : Space.{u,v}} {S U W : Affine}

def CoversUniversal (a : Family X U) : Prop :=
  ∀ (S : Affine) (n : ℕ), Smooth S n → ∀ b : Family X S,
    ∃ W : Affine, Smooth W n ∧ ∃ p : Regular W S, Etale p ∧ Function.Surjective p.map ∧
      ∃ z : Regular W U, Nonempty (a.obj (z.app W.universal) ⟶ b.obj (p.app W.universal))

def CoversPoints (a : Family X U) : Prop :=
  ∀ (S : Affine) (n : ℕ), Smooth S n → ∀ x : X.fiber S.Coord,
    ∃ W : Affine, Smooth W n ∧ ∃ p : Regular W S, Etale p ∧ Function.Surjective p.map ∧
      ∃ z : Regular W U, Nonempty (a.obj (z.app W.universal) ⟶ (X.pull p.pullCoord).obj x)

variable {a : Family X U}

theorem covers_iff_universal : Covers a ↔ CoversUniversal a := by
  constructor
  · intro h V n hs b
    obtain ⟨c⟩ := h V n hs b
    exact ⟨c.W,c.smooth,c.p,c.etale,c.surj,c.z,⟨c.iso.app c.W.universal⟩⟩
  · intro h V n hs b
    obtain ⟨T,hT,p,hp,s,z,⟨r⟩⟩ := h V n hs b
    exact ⟨⟨T,hT,p,hp,s,z,Lift.ofUniversal r⟩⟩

def Family.atUniversal (b : Family X S) (p : Regular W S) :
    (X.pull p.pullCoord).obj (b.obj S.universal) ⟶ b.obj (p.app W.universal) :=
  b.along p.pullCoord _ _ (push_evaluate _)

theorem CoversPoints.covers (h : CoversPoints a) : Covers a := by
  apply covers_iff_universal.mpr
  intro V n hs b
  obtain ⟨T,hT,p,hp,s,z,⟨r⟩⟩ := h V n hs (b.obj V.universal)
  exact ⟨T,hT,p,hp,s,z,⟨r ≫ b.atUniversal p⟩⟩

theorem Covers.points (h : Covers a) (hX : X.Coherent) : CoversPoints a := by
  intro V n hs x
  exact covers_iff_universal.mp h V n hs (RepresentableFamilies.family hX x)

theorem covers_iff_points (hX : X.Coherent) : Covers a ↔ CoversPoints a :=
  ⟨fun h => h.points hX,CoversPoints.covers⟩

end LeanK6.Divisibility.Algebraic.Fibered
end
