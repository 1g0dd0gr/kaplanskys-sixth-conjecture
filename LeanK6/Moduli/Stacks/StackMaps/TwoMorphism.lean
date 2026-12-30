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

public import LeanK6.Moduli.Stacks.StackMaps.Fiber
public import LeanK6.Moduli.Stacks.StackMaps.Morphism

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic
open MvPolynomial

variable {A D Z : Presentation} {f g : Morphism A D Z}

structure TwoMorphism (f g : Morphism A D Z) where
  r : Regular (Affine.fiber f.p g.p) Z.R
  source : ∀ (K : Type) [CommRing K] [Algebra ℂ K] (u : f.W.Pt K) (v : g.W.Pt K)
    (h : f.p.app u = g.p.app v), Z.s.app (r.app (Affine.glue u v h)) = f.z.app u
  target : ∀ (K : Type) [CommRing K] [Algebra ℂ K] (u : f.W.Pt K) (v : g.W.Pt K)
    (h : f.p.app u = g.p.app v), Z.t.app (r.app (Affine.glue u v h)) = g.z.app v
  natural : ∀ (K : Type) [CommRing K] [Algebra ℂ K]
    (u v : f.W.Pt K) (u' v' : g.W.Pt K) (a : A.R.Pt K) (d : D.R.Pt K)
    (h : Affine.pair (A.s.app a) (D.s.app d) = f.p.app u)
    (k : Affine.pair (A.t.app a) (D.t.app d) = f.p.app v)
    (l : Affine.pair (A.s.app a) (D.s.app d) = g.p.app u')
    (m : Affine.pair (A.t.app a) (D.t.app d) = g.p.app v'),
    Z.mul (f.r.app u v a d h k) (r.app (Affine.glue v v' (k.symm.trans m)))
      (((f.laws K).target u v a d h k).trans (source K v v' _).symm) =
    Z.mul (r.app (Affine.glue u u' (h.symm.trans l))) (g.r.app u' v' a d l m)
      ((target K u u' _).trans ((g.laws K).source u' v' a d l m).symm)

namespace TwoMorphism

variable (η : TwoMorphism f g) {K L : Type} [CommRing K] [CommRing L] [Algebra ℂ K] [Algebra ℂ L]

def app (u : f.W.Pt K) (v : g.W.Pt K) (h : f.p.app u = g.p.app v) : Z.R.Pt K :=
  η.r.app (Affine.glue u v h)

theorem push_app (φ : K →ₐ[ℂ] L) (u : f.W.Pt K) (v : g.W.Pt K) (h : f.p.app u = g.p.app v) :
    Affine.push φ (η.app u v h) = η.app (Affine.push φ u) (Affine.push φ v)
      (by rw [← f.p.push_app,← g.p.push_app,h]) := by
  unfold app
  rw [η.r.push_app,Affine.push_glue]

end TwoMorphism

end LeanK6.Divisibility.Algebraic
end
