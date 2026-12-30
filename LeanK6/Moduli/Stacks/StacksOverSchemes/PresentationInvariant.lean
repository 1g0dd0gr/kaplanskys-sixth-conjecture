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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.ProjectionAtlas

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

namespace PositiveFormStack.Points
open StackOnSite

variable {A Z : PositiveFormStack.{u,v}} (h : A.X = Z.X) (d : A.points)

def changeObject (x : A.points) :
    (changeAtlas h d).obj (A.stack.complexPoints.obj x) ≅ Z.stack.complexPoints.obj (copyPoint h x) :=
  Z.stack.complexPoints.mapIso (eqToIso (rechart_point h d x))

def changePaths (x y : A.points) :
    A.stack.Path x y ≃ Z.stack.Path (copyPoint h x) (copyPoint h y) :=
  let P := changeAtlasEquivalence h d
  let e := P.fullyFaithfulFunctor.homEquiv
    (X:=A.stack.complexPoints.obj x) (Y:=A.stack.complexPoints.obj y)
  (e.trans (changeObject h d x).homFromEquiv).trans (changeObject h d y).homToEquiv

theorem changePaths_apply (x y : A.points) (p : A.stack.Path x y) :
    Z.stack.complexPath (changePaths h d x y p) =
      ((changeObject h d x).inv ≫ (changeAtlas h d).map (A.stack.complexPath p)) ≫
        (changeObject h d y).hom := rfl

theorem changePaths_comp (x y z : A.points) (p : A.stack.Path x y) (q : A.stack.Path y z) :
    changePaths h d x z (p ≫ q) = changePaths h d x y p ≫ changePaths h d y z q := by
  change Z.stack.complexPath (changePaths h d x z (p ≫ q)) =
    Z.stack.complexPath (changePaths h d x y p) ≫ Z.stack.complexPath (changePaths h d y z q)
  rw [changePaths_apply,changePaths_apply,changePaths_apply,
    show A.stack.complexPath (p ≫ q) = A.stack.complexPath p ≫ A.stack.complexPath q from rfl,
    (changeAtlas h d).map_comp]
  simp only [Category.assoc,Iso.hom_inv_id_assoc]

variable (E : System Z) (ss : E.Semisimple)

def changeClasses : E.H ≃ₗ[ℂ] (E.pull (changeAtlas h d)).H :=
  E.classEquivalence (changeAtlasEquivalence h d)

theorem presentation_equiv (a : E.H) (x : A.points) (u : A.tangent x) :
    E.parallel (changeObject h d x).hom
      (evaluate (E.pull (changeAtlas h d))
        (harmonic _ (rechart_semisimple h d E ss) (changeClasses h d E a)) x u) =
      evaluate E (harmonic E ss a) (copyPoint h x) (copyJet h x u) := by
  change E.parallel (Z.stack.complexPoints.map (eqToHom (rechart_point h d x)))
      (evaluate (E.pull (changeAtlas h d))
        (harmonic _ (rechart_semisimple h d E ss) (E.pullH (changeAtlas h d) a)) x u) =
      evaluate E (harmonic E ss a) (copyPoint h x) (copyJet h x u)
  rw [harmonic_rechart,← rechart_differential]
  exact evaluate_eqToHom E (rechart_point h d x) _ _

theorem presentation_inverse (b : (E.pull (changeAtlas h d)).H) (x : A.points) (u : A.tangent x) :
    evaluate (E.pull (changeAtlas h d))
        (harmonic _ (rechart_semisimple h d E ss) b) x u =
    E.T (changeObject h d x).hom
      (evaluate E (harmonic E ss ((changeClasses h d E).symm b)) (copyPoint h x) (copyJet h x u)) := by
  rw [← presentation_equiv h d E ss, E.T_parallel,LinearEquiv.apply_symm_apply]

end PositiveFormStack.Points

end LeanK6.Divisibility.Algebraic.Fibered
end
