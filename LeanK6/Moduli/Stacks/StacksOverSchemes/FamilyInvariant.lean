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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.PresentationInvariant
public import LeanK6.Moduli.Stacks.StacksOverSchemes.Main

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

namespace StackOnSite

variable {J : GrothendieckTopology Site} {X D Y X' D' Y' : StackOnSite.{u,v} J}
    (a : X = X') (b : D = D') (c : Y = Y')
    (f : Pseudofunctor.StrongTrans (Diagram.product X.F D.F) Y.F)

def copyMap : Pseudofunctor.StrongTrans (Diagram.product X'.F D'.F) Y'.F := by
  subst X' D' Y'
  exact f

variable (x : X.space.fiber ℂ) (d : D.space.fiber ℂ)

theorem copyMap_point :
    copyPoint c (((X.pairMap D Y f).map ℂ).obj (x,d)) =
      ((X'.pairMap D' Y' (copyMap a b c f)).map ℂ).obj (copyPoint a x,copyPoint b d) := by
  subst X' D' Y'
  rfl

theorem copyMap_jet (w : Deformation.Classes x) :
    (copyMap_point a b c f x d ▸
      copyJet c _ ((X.pairMap D Y f).pushJet w (Deformation.zero d)) :
        Deformation.Classes (((X'.pairMap D' Y' (copyMap a b c f)).map ℂ).obj
          (copyPoint a x,copyPoint b d))) =
    (X'.pairMap D' Y' (copyMap a b c f)).pushJet (copyJet a x w)
      (Deformation.zero (copyPoint b d)) := by
  subst X' D' Y'
  rfl

end StackOnSite

namespace PositiveFormStack.Points
open StackOnSite

variable {A D Z A' D' Z' : PositiveFormStack.{u,v}}
    (a : A.X = A'.X) (b : D.X = D'.X) (c : Z.X = Z'.X)
    (f : Map A D Z)

abbrev reindexFamily : Map A' D' Z' := copyMap a b c f

theorem value_reindex (x : A.points) (d : D.points) :
    copyPoint c (value f x d) = value (reindexFamily a b c f) (copyPoint a x) (copyPoint b d) :=
  copyMap_point a b c f x d

theorem jet_reindex (x : A.points) (d : D.points) (w : A.tangent x) :
    (value_reindex a b c f x d ▸ copyJet c _ (differential f x d w) :
      Z'.tangent (value (reindexFamily a b c f) (copyPoint a x) (copyPoint b d))) =
    differential (reindexFamily a b c f) (copyPoint a x) (copyPoint b d) (copyJet a x w) :=
  copyMap_jet a b c f x d w

variable (z : Z.points) (E : System Z') (ss : E.Semisimple) (α : E.H)

abbrev onReindexedFamily (x : A.points) (d : D.points)
    (v : (E.pull (changeAtlas c z)).fiber (Z.stack.complexPoints.obj (value f x d))) :=
  E.parallel (Z'.stack.complexPoints.map (eqToHom (value_reindex a b c f x d)))
    (E.parallel (changeObject c z (value f x d)).hom v)

theorem presentation_pullback (x : A.points) (d : D.points) (w : A.tangent x) :
    onReindexedFamily a b c f z E x d
      (pullback f (E.pull (changeAtlas c z))
        (harmonic _ (rechart_semisimple c z E ss) (changeClasses c z E α)) d x w) =
    pullback (reindexFamily a b c f) E (harmonic E ss α)
      (copyPoint b d) (copyPoint a x) (copyJet a x w) := by
  unfold onReindexedFamily pullback
  rw [presentation_equiv, evaluate_eqToHom, jet_reindex]

variable {d d' : D.points} (γ : D.stack.Path d d')

theorem presentation_parallel (x : A.points) (w : A.tangent x) :
    let M := E.pull (changeAtlas c z)
    let η := harmonic M (rechart_semisimple c z E ss) (changeClasses c z E α)
    let v := pullback f M η d x w
    onReindexedFamily a b c f z E x d'
      ((parallel f M γ).app (A.stack.complexPoints.obj x) v) =
      (parallel (reindexFamily a b c f) E (changePaths b d d d' γ)).app
        (A'.stack.complexPoints.obj (copyPoint a x))
          (onReindexedFamily a b c f z E x d v) := by
  intro M η v
  have hη : Canonical M (rechart_semisimple c z E ss) η := ⟨_,rfl⟩
  have g := congrFun (congrFun (lemma_4_1 f M _ η hη γ) x) w
  change pullback f M η d' x w =
    (parallel f M γ).app (A.stack.complexPoints.obj x) v at g
  rw [← g]
  unfold v η M
  rw [presentation_pullback,presentation_pullback]
  exact congrFun (congrFun (lemma_4_1 (reindexFamily a b c f) E ss
    (harmonic E ss α) ⟨_,rfl⟩ (changePaths b d d d' γ)) (copyPoint a x)) (copyJet a x w)

end PositiveFormStack.Points

end LeanK6.Divisibility.Algebraic.Fibered
end
