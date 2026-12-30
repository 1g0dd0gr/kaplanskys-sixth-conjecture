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

public import LeanK6.Moduli.Stacks.Properness.CoordinateRing

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic
open MvPolynomial

structure NaturalMap (X Y : Affine) where
  app : ∀ {K : Type} [CommRing K] [Algebra ℂ K], X.Pt K → Y.Pt K
  push_app : ∀ {K L : Type} [CommRing K] [CommRing L] [Algebra ℂ K] [Algebra ℂ L]
    (φ : K →ₐ[ℂ] L) (x : X.Pt K), Affine.push φ (app x) = app (Affine.push φ x)

variable {X Y : Affine} {K : Type} [CommRing K] [Algebra ℂ K]

def Regular.toNatural (f : Regular X Y) : NaturalMap X Y where
  app := f.app
  push_app := f.push_app

namespace NaturalMap

@[ext] theorem ext {f g : NaturalMap X Y}
    (h : ∀ (K : Type) [CommRing K] [Algebra ℂ K] (x : X.Pt K), f.app x = g.app x) :
    f = g := by
  cases f
  cases g
  congr
  funext K _ _ x
  exact h K x

theorem eval_universal (f : NaturalMap X Y) (x : X.Pt K) :
    Affine.push (Affine.evaluate x) (f.app X.universal) = f.app x := by
  rw [f.push_app,Affine.push_evaluate]

theorem eq_iff {f g : NaturalMap X Y} :
    f = g ↔ f.app X.universal = g.app X.universal := by
  refine ⟨fun h => h ▸ rfl,fun h => ext fun _ _ _ x => ?_⟩
  rw [← f.eval_universal x,← g.eval_universal x,h]

def ofPoint (y : Y.Pt X.Coord) : NaturalMap X Y where
  app x := Affine.push (Affine.evaluate x) y
  push_app φ x := by
    rw [← Affine.comp_evaluate]
    rfl

theorem ofPoint_universal (y : Y.Pt X.Coord) : (ofPoint y).app X.universal = y := by
  have he : Affine.evaluate X.universal = AlgHom.id ℂ X.Coord :=
    Affine.coord_ext (Affine.push_evaluate _)
  unfold ofPoint
  dsimp only
  rw [he]
  rfl

def yoneda (X Y : Affine) : NaturalMap X Y ≃ Y.Pt X.Coord where
  toFun f := f.app X.universal
  invFun := ofPoint
  left_inv _ := eq_iff.mpr (ofPoint_universal _)
  right_inv := ofPoint_universal

variable (f : NaturalMap X Y)

def polynomial (i : Y.I) : MvPolynomial X.I ℂ :=
  (Ideal.Quotient.mkₐ_surjective ℂ X.relations ((f.app X.universal).val i)).choose

theorem polynomial_spec (i : Y.I) :
    Ideal.Quotient.mkₐ ℂ X.relations (f.polynomial i) = (f.app X.universal).val i :=
  (Ideal.Quotient.mkₐ_surjective ℂ X.relations ((f.app X.universal).val i)).choose_spec

theorem polynomial_eval (x : X.Pt K) :
    (fun i => aeval x.val (f.polynomial i)) = (f.app x).val := by
  funext i
  rw [← f.eval_universal x]
  change _ = Affine.evaluate x ((f.app X.universal).val i)
  rw [← f.polynomial_spec]
  rfl

def regular : Regular X Y where
  pol := f.polynomial
  lands _ _ _ x := by rw [f.polynomial_eval]; exact (f.app x).property

theorem regular_app (x : X.Pt K) : f.regular.app x = f.app x :=
  Subtype.ext (f.polynomial_eval x)

@[simp] theorem regular_toNatural : f.regular.toNatural = f :=
  ext fun _ _ _ x => f.regular_app x

end NaturalMap

theorem Affine.universal_eval (p : MvPolynomial X.I ℂ) :
    aeval X.universal.val p = Ideal.Quotient.mk X.relations p := by
  change aeval (fun i => Ideal.Quotient.mkₐ ℂ X.relations (MvPolynomial.X i)) p = _
  rw [← comp_aeval_apply,aeval_X_left_apply]
  rfl

theorem Regular.toNatural_eq_iff (f g : Regular X Y) :
    f.toNatural = g.toNatural ↔ ∀ i, f.pol i - g.pol i ∈ X.relations := by
  rw [NaturalMap.eq_iff,Subtype.ext_iff,funext_iff]
  refine forall_congr' fun i => ?_
  change aeval X.universal.val (f.pol i) = aeval X.universal.val (g.pol i) ↔ _
  rw [Affine.universal_eval,Affine.universal_eval,Ideal.Quotient.eq]

end LeanK6.Divisibility.Algebraic
end
