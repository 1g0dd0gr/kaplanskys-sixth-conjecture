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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.Site

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic.Fibered.Example
open CategoryTheory
set_option synthInstance.maxSize 7000

open Opposite Bicategory Pseudofunctor

def star : Discrete Unit := .mk ()

def hom (x y : Discrete Unit) : x ⟶ y := eqToHom (Subsingleton.elim _ _)

theorem hom_eq {x y : Discrete Unit} (f g : x ⟶ y) : f = g := Subsingleton.elim _ _

def iso (x y : Discrete Unit) : x ≅ y := eqToIso (Subsingleton.elim _ _)

theorem cell_eq {C : Cat.{0,0}} {F G : C ⟶ Cat.of (Discrete Unit)} (f g : F ⟶ G) :
    f = g :=
  Cat.Hom₂.ext (NatTrans.ext (funext fun _ => hom_eq _ _))

def diagram : Base ⥤ᵖ Cat.{0,0} :=
  pseudofunctorOfIsLocallyDiscrete (B := Base) (C := Cat.{0,0})
    (fun _ => Cat.of (Discrete Unit)) (fun _ => 𝟙 _)
    (fun _ => Iso.refl _) (fun _ _ => Iso.refl _)
    (by intros; exact cell_eq _ _)
    (by intros; exact cell_eq _ _)
    (by intros; exact cell_eq _ _)

theorem groupoids : Diagram.Groupoids diagram := by
  apply Diagram.of_isIso
  intro _ x y f
  exact ⟨hom y x,hom_eq _ _,hom_eq _ _⟩

theorem descent_equivalence {ι : Type*} {S : Site} {U : ι → Site} (f : ∀ i, U i ⟶ S) :
    (diagram.toDescentData f).IsEquivalence where
  faithful := ⟨fun _ => hom_eq _ _⟩
  full := by
    constructor
    intro x y g
    exact ⟨hom x y,DescentData.hom_ext fun _ => hom_eq _ _⟩
  essSurj := by
    constructor
    intro d
    refine ⟨star,⟨DescentData.isoMk (fun i => iso _ _) ?_⟩⟩
    intros
    exact hom_eq _ _

theorem descent (J : GrothendieckTopology Site) : diagram.IsStack J := by
  apply IsStack.of_isStackFor
  intro S R _
  exact ⟨descent_equivalence _⟩

def terminal : StackOnSite.{0,0} etaleTopology where
  F := diagram
  fibers := groupoids
  descent := descent _

def terminalMap (F : Base ⥤ᵖ Cat.{0,0}) : StrongTrans F diagram where
  app r := ((CategoryTheory.Functor.const (F.obj r)).obj star).toCatHom
  naturality _ := Iso.refl _
  naturality_naturality _ := cell_eq _ _
  naturality_id _ := cell_eq _ _
  naturality_comp _ _ := cell_eq _ _

end LeanK6.Divisibility.Algebraic.Fibered.Example
end
