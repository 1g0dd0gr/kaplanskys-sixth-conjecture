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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.SiteAtlas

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

variable {X : Space.{u,v}} {ι : Type} {c : ι → Diagonal X}
    {K : Type} [Field K] [Algebra ℂ K]

def Distinct (c : ι → Diagonal X) : Prop :=
  ∀ (K : Type) [Field K] [Algebra ℂ K] (i j : ι)
    (x : (c i).U.Pt K) (y : (c j).U.Pt K), ((c i).a.obj x ⟶ (c j).a.obj y) → i = j

abbrev fieldMap (O : ValuationSubring K) [Algebra ℂ O] [IsScalarTower ℂ O K] :=
  IsScalarTower.toAlgHom ℂ O K

def Space.Extends (X : Space.{u,v}) : Prop :=
  ∀ (L : Type) [Field L] [Algebra ℂ L] (O : ValuationSubring L)
    [Algebra ℂ O] [IsScalarTower ℂ O L] (x : X.fiber L),
    ∃ e : ValuedExtension O, ∃ y : X.fiber e.ring,
      Nonempty ((X.pull e.inclusion).obj x ⟶ (X.pull (fieldMap e.ring)).obj y)

def Space.ExtendsClosed (X : Space.{u,v}) : Prop :=
  ∀ (L : Type) [Field L] [Algebra ℂ L] [IsAlgClosed L] (O : ValuationSubring L)
    [Algebra ℂ O] [IsScalarTower ℂ O L] (x : X.fiber L),
    ∃ y : X.fiber O, Nonempty (x ⟶ (X.pull (fieldMap O)).obj y)

def Space.Separated (X : Space.{u,v}) : Prop :=
  ∀ (L : Type) [Field L] [Algebra ℂ L] [IsAlgClosed L] (O : ValuationSubring L)
    [Algebra ℂ O] [IsScalarTower ℂ O L] (x y : X.fiber O),
    Function.Bijective ((X.pull (fieldMap O)).map (X := x) (Y := y))

def Space.Proper (X : Space.{u,v}) : Prop := X.Separated ∧ X.Extends

def IntegralLifts (c : ι → Diagonal X) : Prop :=
  ∀ (L : Type) [Field L] [Algebra ℂ L] [IsAlgClosed L] (O : ValuationSubring L)
    [Algebra ℂ O] [IsScalarTower ℂ O L] (x : X.fiber O),
    ∃ i, ∃ a : (c i).U.Pt O, Nonempty ((c i).a.obj a ⟶ x)

def FieldLifts (c : ι → Diagonal X) : Prop :=
  ∀ (L : Type) [Field L] [Algebra ℂ L] (O : ValuationSubring L)
    [Algebra ℂ O] [IsScalarTower ℂ O L] (x : X.fiber L),
    ∃ e : ValuedExtension O, ∃ i, ∃ a : (c i).U.Pt e.field,
      Nonempty ((c i).a.obj a ⟶ (X.pull e.inclusion).obj x)


end LeanK6.Divisibility.Algebraic.Fibered
end
