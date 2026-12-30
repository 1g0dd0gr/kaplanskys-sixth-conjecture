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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.ProductData

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic.Fibered
open CategoryTheory
set_option synthInstance.maxSize 7000

universe u v t

open Opposite Bicategory Pseudofunctor
open scoped CategoryTheory.Prod Classical

namespace Diagram

variable (F G : Base ⥤ᵖ Cat.{v,u})

theorem product_descent {ι : Type t} {S : Site} {U : ι → Site} (f : ∀ i, U i ⟶ S)
    (hF : (F.toDescentData f).IsEquivalence) (hG : (G.toDescentData f).IsEquivalence) :
    ((product F G).toDescentData f).IsEquivalence := by
  let e := (F.toDescentData f).asEquivalence.prod (G.toDescentData f).asEquivalence
  exact CategoryTheory.Functor.isEquivalence_of_iso
    (F := (e.trans (ProductData.equivalence F G f)).functor)
    (ProductData.toDescentDataIso F G f)

theorem product_isStack {J : GrothendieckTopology Site} (hF : F.IsStack J) (hG : G.IsStack J) :
    (product F G).IsStack J := by
  apply IsStack.of_isStackFor
  intro S R h
  exact ⟨product_descent F G _ (F.isStackFor' R h).isEquivalence (G.isStackFor' R h).isEquivalence⟩

end Diagram

namespace StackOnSite

variable {J : GrothendieckTopology Site} (X Y : StackOnSite.{u,v} J)

def product : StackOnSite.{u,v} J where
  F := Diagram.product X.F Y.F
  fibers := Diagram.product_groupoids X.F Y.F X.fibers Y.fibers
  descent := Diagram.product_isStack X.F Y.F X.descent Y.descent

theorem product_diagram : (X.product Y).F = Diagram.product X.F Y.F := rfl

theorem product_points (K : Type) [CommRing K] [Algebra ℂ K] :
    (X.product Y).space.fiber K = (X.space.fiber K × Y.space.fiber K) := rfl

theorem product_pull {K L : Type} [CommRing K] [CommRing L]
    [Algebra ℂ K] [Algebra ℂ L] (φ : K →ₐ[ℂ] L) :
    (X.product Y).space.pull φ = (X.space.pull φ).prod (Y.space.pull φ) := rfl

def pairMap (Z : StackOnSite.{u,v} J)
    (α : Pseudofunctor.StrongTrans (X.product Y).F Z.F) :
    PairMap X.space Y.space Z.space :=
  let g := (X.product Y).morphism Z α
  { map := g.map
    base := g.base
    unit := g.unit
    chain := g.chain }

end StackOnSite

end LeanK6.Divisibility.Algebraic.Fibered
end
