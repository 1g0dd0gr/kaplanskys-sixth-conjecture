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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.ProjectionPart
public import LeanK6.Moduli.Stacks.StacksOverSchemes.PieceEquivalence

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

open Orbifold.Coproduct
namespace Projection

variable {X Y : StackOnSite.{u,v} etaleTopology}
    (G : Geometry X.space) (H : Geometry X.space) (K : Geometry Y.space)

abbrev family : Stack.Map ⟨X,G⟩ ⟨Y,K⟩ ⟨X,H⟩ :=
  StackOnSite.forgetTo rfl Y

local notation "F" => family G H K

theorem target (i : G.I) (j : K.I) :
    G.tag H i = (Stack.model (F) i j).k := by
  let R := (Stack.model (F) i j).cover
  apply (G.tag_eq H).mpr
  let x := (G.chart i).presentation.point (G.inhabited i).some
  let y := (K.chart j).presentation.point (K.inhabited j).some
  obtain ⟨z,_⟩ := R.surj (Affine.pair x y)
  exact ⟨Affine.left (R.p.map z),R.z.map z,⟨inv (R.iso.app z)⟩⟩

theorem piece (i : G.I) (j : K.I) (d : (K.dm.charts j).Orb) :
    (((Stack.present (F)).parts i j).obj d).IsEquivalence := by
  have e := target G H K i j
  have S := G.coverTo H i
  have T := G.coverFrom H i
  rw [e] at S T
  exact part (G.chart i).chart (K.chart j).chart (H.chart _).chart
    (Stack.model (F) i j).cover S T (G.dm.metric i) (K.dm.metric j) d

theorem on_atlas (d : K.dm.Orb) :
    (Stack.slice (F) d).IsEquivalence := by
  obtain ⟨j,d,rfl⟩ := all_objects K.dm.charts d
  have bij : Function.Bijective (fun i => (Stack.model (F) i j).k) := by
    rw [show (fun i => (Stack.model (F) i j).k) = G.tag H from
      funext fun i => (target G H K i j).symm]
    exact (G.indexEquiv H).bijective
  exact joined_equivalence G.dm.charts H.dm.charts _ (fun i =>
    ((Stack.present (F)).parts i j).obj d) bij (fun i => piece G H K i j d)

theorem on_complex (d : (Stack.mk Y K).points) :
    (Stack.complexSlice (F) d).IsEquivalence := by
  have eG : (Stack.mk X G).toOrb.IsEquivalence :=
    (Stack.mk X G).complexEquivalence.isEquivalence_functor
  have eH : (Stack.mk X H).toOrb.IsEquivalence :=
    (Stack.mk X H).complexEquivalence.isEquivalence_functor
  have hh := on_atlas G H K ((Stack.mk Y K).asVertex.obj d)
  have t := CategoryTheory.Functor.isEquivalence_of_iso (Stack.complexComparison (F) d)
  exact CategoryTheory.Functor.isEquivalence_of_comp_right _ (Stack.mk X H).toOrb

end Projection

namespace Stack

variable {A D Z : Stack.{u,v}}

theorem change_equivalence (h : A.X = Z.X) (d : D.points) :
    (complexSlice (A:=A) (Z:=Z) (D:=D) (StackOnSite.forgetTo h D.X) d).IsEquivalence := by
  cases A with
  | mk X G =>
    cases Z with
    | mk Y H =>
      change X = Y at h
      subst Y
      exact Projection.on_complex G H D.geo d

end Stack

namespace PositiveFormStack.Points

variable {A Z : PositiveFormStack.{u,v}} (h : A.X = Z.X) (d : A.points)

instance changeAtlas_isEquivalence : (changeAtlas h d).IsEquivalence :=
  Stack.change_equivalence (A:=A.stack) (D:=A.stack) (Z:=Z.stack) h d

def changeAtlasEquivalence : A.stack.ComplexOrb ≌ Z.stack.ComplexOrb :=
  (changeAtlas h d).asEquivalence

end PositiveFormStack.Points

end LeanK6.Divisibility.Algebraic.Fibered
end
