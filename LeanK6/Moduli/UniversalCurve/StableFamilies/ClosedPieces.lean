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

public import LeanK6.Moduli.UniversalCurve.StableFamilies.PieceExt

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 110000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open Finset Topology Filter


open CategoryTheory CategoryTheory.Limits Opposite Algebraic.Fibered

namespace Models

variable {X Y Z W : Site} {F : Siteᵒᵖ ⥤ Type 1}


open Universal AlgebraicGeometry

variable {A B D : SchemeOver}

namespace ClosedCover

variable {P Q L U V W : Scheme.{0}} {I : Type}

variable (i : I → (L ⟶ P)) (f : I → (L ⟶ Q))

structure Pieces : Prop where
  closed : ∀ k, IsClosedImmersion (i k)
  cover : ∀ x : P, ∃ k, x ∈ Set.range (i k)
  double : ∀ x : P, ∃ k l, ∀ j, x ∈ Set.range (i j) → j = k ∨ j = l

def Agree : Prop :=
  ∀ (k l : I) {Z : Scheme.{0}} (a b : Z ⟶ L), a ≫ i k = b ≫ i l → a ≫ f k = b ≫ f l

def Realizes (a : U ⟶ P) (g : U ⟶ Q) : Prop :=
  ∀ (k : I) {Z : Scheme.{0}} (b : Z ⟶ U) (c : Z ⟶ L),
    b ≫ a = c ≫ i k → b ≫ g = c ≫ f k

variable {i f}

theorem Agree.points (u : Agree i f) (k l : I) (a b : L) (e : i k a = i l b) :
    f k a = f l b := by
  obtain ⟨z,r,s⟩ := Scheme.Pullback.exists_preimage_pullback a b e
  rw [← r,← s,← Scheme.Hom.comp_apply,← Scheme.Hom.comp_apply,u k l _ _ pullback.condition]

theorem Pieces.ext [AlgebraicGeometry.IsReduced P] (h : Pieces i) {f g : P ⟶ Q}
    (e : ∀ k, i k ≫ f = i k ≫ g) : f = g := by
  apply LocallyEqual.ext
  intro x
  obtain ⟨k,l⟩ := h.cover x
  exact ⟨_,_,l,e k⟩

theorem Pieces.restrict (h : Pieces i) {u : U ⟶ P} {v : V ⟶ P}
    {r : U ⟶ Q} {s : V ⟶ Q} (a : Realizes i f u r) (b : Realizes i f v s)
    [AlgebraicGeometry.IsReduced W] (g : W ⟶ U) (k : W ⟶ V) (e : g ≫ u = k ≫ v) :
    g ≫ r = k ≫ s := by
  apply LocallyEqual.ext
  intro x
  obtain ⟨j,y,l⟩ := h.cover ((g ≫ u) x)
  obtain ⟨z,t,_⟩ := Scheme.Pullback.exists_preimage_pullback x y l.symm
  let m := pullback.fst (g ≫ u) (i j)
  let n := pullback.snd (g ≫ u) (i j)
  have p : m ≫ g ≫ u = n ≫ i j := pullback.condition
  refine ⟨_,m,⟨z,t⟩,?_⟩
  rw [← Category.assoc,← Category.assoc]
  exact (a j _ n (by rw [Category.assoc,p])).trans (b j _ n (by rw [Category.assoc,← e,p])).symm

end ClosedCover

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
