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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.Space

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

variable {X : Space.{u,v}} {S U W : Affine}

structure Lift (a : Family X U) (b : Family X S) (p : Regular W S) (z : Regular W U) where
  app : ∀ {K : Type} [CommRing K] [Algebra ℂ K] (w : W.Pt K),
    a.obj (z.app w) ⟶ b.obj (p.app w)
  natural : ∀ {K L : Type} [CommRing K] [CommRing L] [Algebra ℂ K] [Algebra ℂ L]
    (φ : K →ₐ[ℂ] L) (w : W.Pt K),
    (X.pull φ).map (app w) ≫ b.along φ _ _ (p.push_app φ w) =
      a.along φ _ _ (z.push_app φ w) ≫ app (Affine.push φ w)

structure Cover (a : Family X U) (b : Family X S) (n : ℕ) where
  W : Affine
  smooth : Smooth W n
  p : Regular W S
  etale : Etale p
  surj : Function.Surjective p.map
  z : Regular W U
  iso : Lift a b p z

def Covers (a : Family X U) : Prop :=
  ∀ (S : Affine) (n : ℕ), Smooth S n → ∀ b : Family X S, Nonempty (Cover a b n)

end LeanK6.Divisibility.Algebraic.Fibered
end
