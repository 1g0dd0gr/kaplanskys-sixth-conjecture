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

public import LeanK6.Moduli.Stacks.ChartMaps.Germ

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.ChartMaps
open CategoryTheory LeanK6.Divisibility.Orbifold LeanK6.PeriodMaps
open Set Filter Topology
open scoped Classical unitInterval CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {A B R : Orbifold.Atlas}

open Uniformization GeneralForms
open scoped ContDiff RealInnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 7000

namespace LocalMap
variable {D : Normal A} {K : Normal B} {F : LocalMap R B} {L : A.Map R} {x : A.Orb}
variable [LocallyPathConnectedSpace R.Obj]

namespace Germ
variable (g : Germ D K F L x)

def initial :
    (L.induced ⋙ F.induced).obj x ⟶ g.y :=
  F.induced.map (L.induced.map (D.leg x 0)) ≫
    B.jump (g.toChart 0 g.init) ≫ inv (K.leg g.y (g.φ 0))

theorem lift {z : D.E} (hz : z ∈ g.V) (p : Path 0 z) (hp : range p ⊆ g.V) :
    (L.induced ⋙ F.induced).map (D.leg x z) ≫ B.jump (g.toChart z hz) =
      g.initial ≫ K.leg g.y (g.φ z) := by
  rw [Functor.comp_map,← Normal.map_leg D L,F.induced.map_comp,
    Category.assoc,g.square hz p hp,← K.leg_add g.y (g.φ 0) (g.φ z)]
  unfold initial
  simp only [Category.assoc,IsIso.inv_hom_id_assoc]

def branch : Normal.Branch D K (L.induced ⋙ F.induced) x where
  point := g.y
  arrow := g.initial
  φ := g.φ
  centre := g.centred
  hol := g.hol
  nearby := by
    filter_upwards [segment_small g.near,g.near] with z hp hz
    exact ⟨g.toChart z hz,g.lift hz _ hp⟩

end Germ

def Holomorphic (D : Normal A) (K : Normal B) (F : LocalMap R B) (L : A.Map R) :=
  ∀ x : A.Orb, Nonempty (Germ D K F L x)

theorem Holomorphic.analytic (h : Holomorphic D K F L) :
    D.Analytic K (L.induced ⋙ F.induced) :=
  Normal.analytic_iff.mpr ⟨(Normal.respects L).comp F.charted,fun x => ⟨(h x).some.branch⟩⟩

end LocalMap

end LeanK6.Divisibility.ChartMaps
end

