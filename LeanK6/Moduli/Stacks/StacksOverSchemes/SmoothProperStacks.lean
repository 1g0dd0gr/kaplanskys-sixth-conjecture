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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.Presentation
public import LeanK6.Moduli.Stacks.StacksOverSchemes.Extension
public import LeanK6.Moduli.Stacks.StacksOverSchemes.Stack
public import LeanK6.Moduli.Stacks.StacksOverSchemes.ProductDescent
public import LeanK6.Moduli.Stacks.StacksOverSchemes.ProductUniversal
public import LeanK6.Moduli.Stacks.StacksOverSchemes.Orbit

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

structure SmoothProperEtaleStack where
  X : StackOnSite.{u,v} etaleTopology
  I : Type
  [finite : Finite I]
  chart : I → Diagonal X.space
  atlas : IsAtlas chart
  distinct : Distinct chart
  dim : I → ℕ
  smooth : ∀ i, Algebra.Smooth ℂ (chart i).U.Coord
  rank : ∀ i, ∀ x : (chart i).U.C, TangentDim (chart i).U x (dim i)
  source : ∀ i, (chart i).s.pullCoord.toRingHom.Etale
  target : ∀ i, (chart i).t.pullCoord.toRingHom.Etale
  proper : X.space.Proper

attribute [instance] SmoothProperEtaleStack.finite

namespace SmoothProperEtaleStack

variable (T : SmoothProperEtaleStack.{u,v})

def charts (i : T.I) : SmoothChart T.X.space where
  toDiagonal := T.chart i
  dim := T.dim i
  smooth := T.smooth i
  rank := T.rank i
  source := T.source i
  target := T.target i
  diagonal := T.proper.1.finite (T.chart i)
  proper := T.atlas.integral.proper T.distinct T.proper.2.closed i

abbrev rep (i : T.I) := (T.charts i).rep

abbrev part (i : T.I) := (T.rep i).presentation

theorem covered : Covered T.rep := IsAtlas.covered T.rep T.atlas

end SmoothProperEtaleStack

structure PositiveFormStack extends SmoothProperEtaleStack.{u,v} where
  connected : ∀ i, ConnectedSpace (toSmoothProperEtaleStack.part i).Orbit
  metric : ∀ i, ClosedHermitianForm (toSmoothProperEtaleStack.part i)

namespace PositiveFormStack

variable (T : PositiveFormStack.{u,v})

def geometry : Geometry T.X.space where
  I := T.I
  chart := T.rep
  covers := T.covered
  disjoint i j := T.distinct ℂ i j
  inhabited i := ((T.part i).orbit_connected_iff.mp (T.connected i)).1
  connected i := ((T.part i).orbit_connected_iff.mp (T.connected i)).2
  kahler := T.metric

def stack : Stack.{u,v} := ⟨T.X,T.geometry⟩

abbrev Orb := T.stack.Orb

abbrev points := T.stack.points

abbrev Map (D Z : PositiveFormStack.{u,v}) :=
  Pseudofunctor.StrongTrans (T.X.product D.X).F Z.X.F

end PositiveFormStack


end LeanK6.Divisibility.Algebraic.Fibered
end
