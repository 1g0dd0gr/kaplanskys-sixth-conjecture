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

public import LeanK6.Moduli.Stacks.ChartMaps.Descent
public import LeanK6.Moduli.Stacks.Uniformization.Families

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

structure Germ (D : Normal A) (K : Normal B) (F : LocalMap R B) (L : A.Map R) (x : A.Orb) where
  i : R.Obj
  y : B.Orb
  φ : D.E → K.E
  centred : φ 0 = 0
  hol : ContDiffAt ℂ ∞ φ 0
  V : Set D.E
  near : V ∈ 𝓝 0
  cont : ContinuousOn φ V
  inside : MapsTo (L.onPoints.comp (D.coord x)) V (F.U i)
  arrow : ∀ z, ∀ h : z ∈ V, F.obj i ⟨L.onPoints (D.coord x z),inside h⟩ ⟶ K.coord y (φ z)
  continuous : Continuous fun z : V =>
    (⟨_,_,arrow z.val z.property⟩ : Orbifold.Arrow B.Obj)

namespace Germ
variable (g : Germ D K F L x)

abbrev start (z : D.E) := L.onPoints (D.coord x z)

def toChart (z : D.E) (hz : z ∈ g.V) :
    F.obj (start (L:=L) (D:=D) (x:=x) z) ⟨_,F.mem _⟩ ⟶ K.coord g.y (g.φ z) :=
  F.arrow (F.mem _) (g.inside hz) (𝟙 _) ≫ g.arrow z hz

abbrev init := mem_of_mem_nhds g.near

theorem piece {z : D.E} (hz : z ∈ g.V) (p : Path 0 z) (hp : range p ⊆ g.V) :
    F.piece (g.inside g.init) (g.inside hz) ≫ B.jump (g.arrow z hz) =
      B.jump (g.arrow 0 g.init) ≫ (chart (A:=B) (K.coord g.y)).edge (g.φ 0) (g.φ z) := by
  let r : Path (⟨0,g.init⟩ : g.V) ⟨z,hz⟩ :=
    ⟨⟨fun t => ⟨p t,hp ⟨t,rfl⟩⟩,p.continuous.subtype_mk _⟩,Subtype.ext p.source,Subtype.ext p.target⟩
  have s : Continuous (fun a : g.V =>
      (⟨L.onPoints (D.coord x a.val),g.inside a.property⟩ : F.U g.i)) :=
    ((L.onPoints.comp (D.coord x)).continuous.comp continuous_subtypeVal).subtype_mk _
  rw [F.piece_path _ _ (r.map s),chart_edge _ (p.map' (g.cont.mono hp))]
  exact B.square (r.map g.continuous)

variable [LocallyPathConnectedSpace R.Obj]

theorem square {z : D.E} (hz : z ∈ g.V) (p : Path 0 z) (hp : range p ⊆ g.V) :
    F.induced.map ((chart (A:=R) (L.onPoints.comp (D.coord x))).edge 0 z) ≫
        B.jump (g.toChart z hz) =
      B.jump (g.toChart 0 g.init) ≫ (chart (A:=B) (K.coord g.y)).edge (g.φ 0) (g.φ z) := by
  rw [chart_edge _ p,F.map_inside _ (g.inside g.init) (g.inside hz)
    (by rintro _ ⟨t,rfl⟩; exact g.inside (hp (mem_range_self t)))]
  unfold toChart step change
  simp only [Category.assoc,B.jump_comp]
  erw [← Category.assoc (B.jump (F.arrow (g.inside hz) _ _)),← B.jump_comp,← F.comp,
    Category.id_comp,F.unit,B.jump_id,Category.id_comp,g.piece hz p hp]
  rfl

end Germ

end LocalMap

end LeanK6.Divisibility.ChartMaps
end

