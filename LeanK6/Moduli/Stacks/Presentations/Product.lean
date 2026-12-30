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

public import LeanK6.Moduli.Stacks.Presentations.Affine
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Data.Fintype.Sum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LeanK6.Divisibility.Algebraic
open MvPolynomial

variable {X Y Z : Affine} {K : Type} [CommRing K] [Algebra ℂ K]

abbrev Affine.prod (X Y : Affine) : Affine where
  I := X.I ⊕ Y.I
  J := X.J ⊕ Y.J
  eqn := Sum.elim (fun j => rename Sum.inl (X.eqn j)) (fun j => rename Sum.inr (Y.eqn j))

theorem Affine.prod_iff (u : X.I ⊕ Y.I → K) : u ∈ (X.prod Y).locus K ↔
    u ∘ Sum.inl ∈ X.locus K ∧ u ∘ Sum.inr ∈ Y.locus K := by
  constructor
  · intro h
    exact ⟨fun j => (aeval_rename _ _ _).symm.trans (h (Sum.inl j)),
      fun j => (aeval_rename _ _ _).symm.trans (h (Sum.inr j))⟩
  · rintro ⟨a,b⟩ (j|j)
    · exact (aeval_rename _ _ _).trans (a j)
    · exact (aeval_rename _ _ _).trans (b j)

def Affine.pair (x : X.Pt K) (y : Y.Pt K) : (X.prod Y).Pt K :=
  ⟨Sum.elim x.val y.val,(prod_iff _).mpr ⟨x.property,y.property⟩⟩

def Affine.left (x : (X.prod Y).Pt K) : X.Pt K :=
  ⟨x.val ∘ Sum.inl, ((prod_iff (X:=X) (Y:=Y) x.val).mp x.property).1⟩

def Affine.right (x : (X.prod Y).Pt K) : Y.Pt K :=
  ⟨x.val ∘ Sum.inr, ((prod_iff (X:=X) (Y:=Y) x.val).mp x.property).2⟩

@[simp] theorem Affine.left_pair (x : X.Pt K) (y : Y.Pt K) :
    left (pair x y) = x := rfl

@[simp] theorem Affine.right_pair (x : X.Pt K) (y : Y.Pt K) :
    right (pair x y) = y := rfl

@[simp] theorem Affine.pair_proj (x : (X.prod Y).Pt K) :
    pair (left x) (right x) = x := by
  apply Subtype.ext
  funext i
  cases i <;> rfl

def Affine.homeo (X Y : Affine) : (X.prod Y).C ≃ₜ X.C × Y.C where
  toFun x := (left x,right x)
  invFun p := pair p.1 p.2
  left_inv := pair_proj
  right_inv _ := rfl
  continuous_toFun := by
    refine Continuous.prodMk (Continuous.subtype_mk (continuous_pi fun i => ?_) _)
      (Continuous.subtype_mk (continuous_pi fun i => ?_) _)
    · exact (continuous_apply (Sum.inl i)).comp continuous_subtypeVal
    · exact (continuous_apply (Sum.inr i)).comp continuous_subtypeVal
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    cases i with
    | inl j => exact (continuous_apply j).comp continuous_fst.subtypeVal
    | inr j => exact (continuous_apply j).comp continuous_snd.subtypeVal

def Regular.fst (X Y : Affine) : Regular (X.prod Y) X where
  pol i := MvPolynomial.X (Sum.inl i)
  lands _ _ _ x := by
    simp only [aeval_X]
    exact (Affine.left x).property

def Regular.snd (X Y : Affine) : Regular (X.prod Y) Y where
  pol i := MvPolynomial.X (Sum.inr i)
  lands _ _ _ x := by
    simp only [aeval_X]
    exact (Affine.right x).property

def Regular.pair (f : Regular Z X) (g : Regular Z Y) : Regular Z (X.prod Y) where
  pol := Sum.elim f.pol g.pol
  lands _ _ _ x := (Affine.prod_iff _).mpr ⟨(f.app x).property,(g.app x).property⟩

theorem Regular.pair_app (f : Regular Z X) (g : Regular Z Y) (x : Z.Pt K) :
    (f.pair g).app x = Affine.pair (f.app x) (g.app x) := by
  apply Subtype.ext
  funext i
  cases i <;> rfl

end LeanK6.Divisibility.Algebraic
end
