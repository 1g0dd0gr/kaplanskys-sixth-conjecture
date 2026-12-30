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

public import LeanK6.Moduli.Stacks.StackMaps.RepresentableMaps
public import LeanK6.Moduli.Stacks.Presentations.Product

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic
open MvPolynomial

variable {X X' Y Y' Z : Affine} {K L : Type} [CommRing K] [CommRing L]
  [Algebra ℂ K] [Algebra ℂ L]

theorem Affine.push_pair (φ : K →ₐ[ℂ] L) (x : X.Pt K) (y : Y.Pt K) :
    push φ (pair x y) = pair (push φ x) (push φ y) := by
  apply Subtype.ext
  funext i
  cases i <;> rfl

theorem Affine.pair_inj {x x' : X.Pt K} {y y' : Y.Pt K} :
    pair x y = pair x' y' ↔ x = x' ∧ y = y' :=
  ⟨fun h => ⟨congrArg (left (X:=X) (Y:=Y)) h,congrArg (right (X:=X) (Y:=Y)) h⟩,
    fun h => congrArg₂ pair h.1 h.2⟩

namespace Regular

variable (f : Regular X X') (g : Regular Y Y')

def cross : Regular (X.prod Y) (X'.prod Y') where
  pol := Sum.elim (fun i => rename Sum.inl (f.pol i)) (fun j => rename Sum.inr (g.pol j))
  lands _ _ _ w := by
    apply (Affine.prod_iff _).mpr
    constructor
    · simp only [Function.comp_def,Sum.elim_inl,aeval_rename]
      exact (f.app (Affine.left w)).property
    · simp only [Function.comp_def,Sum.elim_inr,aeval_rename]
      exact (g.app (Affine.right w)).property

theorem cross_app (x : X.Pt K) (y : Y.Pt K) :
    (cross f g).app (Affine.pair x y) = Affine.pair (f.app x) (g.app y) := by
  apply Subtype.ext
  funext i
  cases i with
  | inl j => exact aeval_rename _ _ _
  | inr j => exact aeval_rename _ _ _

end Regular

abbrev Affine.fiber (f : Regular X Z) (g : Regular Y Z) : Affine where
  I := X.I ⊕ Y.I
  J := (X.prod Y).J ⊕ Z.I
  eqn := Sum.elim (X.prod Y).eqn
    (fun i => rename Sum.inl (f.pol i) - rename Sum.inr (g.pol i))

namespace Affine

variable {f : Regular X Z} {g : Regular Y Z}

def forget (w : (fiber f g).Pt K) : (X.prod Y).Pt K :=
  ⟨w.val,fun j => w.property (Sum.inl j)⟩

theorem fiber_iff (x : X.Pt K) (y : Y.Pt K) :
    (pair x y).val ∈ (fiber f g).locus K ↔ f.app x = g.app y := by
  constructor
  · intro h
    apply Subtype.ext
    funext i
    have e : aeval (pair x y).val (rename Sum.inl (f.pol i) - rename Sum.inr (g.pol i)) = 0 :=
      h (Sum.inr i)
    rw [map_sub,aeval_rename,aeval_rename,sub_eq_zero] at e
    exact e
  · intro h j
    cases j with
    | inl i => exact (pair x y).property i
    | inr i =>
      change aeval (pair x y).val (rename Sum.inl (f.pol i) - rename Sum.inr (g.pol i)) = 0
      rw [map_sub,aeval_rename,aeval_rename,sub_eq_zero]
      exact congrArg (fun z : Z.Pt K => z.val i) h

def glue (x : X.Pt K) (y : Y.Pt K) (h : f.app x = g.app y) : (fiber f g).Pt K :=
  ⟨_,(fiber_iff x y).mpr h⟩

theorem compatible (w : (fiber f g).Pt K) :
    f.app (left (forget w)) = g.app (right (forget w)) := by
  apply (fiber_iff _ _).mp
  rw [pair_proj]
  exact w.property

theorem push_glue (φ : K →ₐ[ℂ] L) (x : X.Pt K) (y : Y.Pt K) (h : f.app x = g.app y) :
    push φ (glue x y h) = glue (push φ x) (push φ y)
      (by rw [← f.push_app,← g.push_app,h]) :=
  Subtype.ext (congrArg (fun z : (X.prod Y).Pt L => z.val) (push_pair φ x y))

end Affine

end LeanK6.Divisibility.Algebraic
end
