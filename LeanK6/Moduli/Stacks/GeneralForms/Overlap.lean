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

public import LeanK6.Moduli.Stacks.GeneralForms.Region

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 7500
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 6000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic LeanK6.Divisibility.Orbifold
open LeanK6.PeriodMaps.Harmonic.Elliptic
open ClosedHermitianForm (coords)
open Topology Filter Metric Set
open scoped RealInnerProductSpace ContDiff
attribute [local instance] InnerProductSpace.complexToReal

namespace LeanK6.Divisibility.GeneralForms



namespace Teardrop
open Orbifold.WeightedLine
open scoped unitInterval

theorem deform_segment {X : Type} [TopologicalSpace X] {f g : C(X,Obj)}
    (H : f.Homotopy g) {x y : X} (p : Path x y) :
    atlas.segment ⟦p.map f.continuous⟧ ≫ atlas.segment ⟦H.evalAt y⟧ =
      atlas.segment ⟦H.evalAt x⟧ ≫ atlas.segment ⟦p.map g.continuous⟧ := by
  rw [← atlas.segment_trans,← atlas.segment_trans]
  exact congrArg atlas.segment (_root_.Quotient.sound (Path.Homotopic.map_trans_evalAt H p))

theorem exit_edge (b : Bool) {x y : region b} (p : Path x y) :
    atlas.segment ⟦p.map (inclusion b).continuous⟧ ≫ exitPath b y = exitPath b x := by
  have e : atlas.segment ⟦p.map (line b).continuous⟧ =
      (chart (A:=atlas) (endLine b)).edge (axis b x) (axis b y) :=
    (chart_edge (A:=atlas) (endLine b) (p.map ((axis b).comp (inclusion b)).continuous)).symm
  unfold exitPath
  erw [← Category.assoc,deform_segment,Category.assoc,e,← Category.assoc
    ((chart (A:=atlas) (endLine b)).edge (axis b x) (axis b y)),Plot.comp]
  rfl

theorem exit_segment (b : Bool) {x y : Obj} (p : Path x y)
    (hx : x ∈ region b) (hy : y ∈ region b) (hp : ∀ t, p t ∈ region b) :
    atlas.segment ⟦p⟧ ≫ exitPath b ⟨y,hy⟩ = exitPath b ⟨x,hx⟩ := by
  let q : Path (⟨x,hx⟩ : region b) ⟨y,hy⟩ :=
    ⟨⟨fun t => ⟨p t,hp t⟩,p.continuous.subtype_mk _⟩,Subtype.ext p.source,Subtype.ext p.target⟩
  exact exit_edge b q

def across {x : Obj} (hu : x.u ≠ 0) (hv : x.v ≠ 0) : Path x hub where
  toFun t := ⟨PathConnectedSpace.somePath (Units.mk0 x.u hu) 1 t,
    PathConnectedSpace.somePath (Units.mk0 x.v hv) 1 t,
    Or.inl (Units.ne_zero _)⟩
  continuous_toFun := by
    apply continuous_induced_rng.mpr
    exact (Units.continuous_val.comp (PathConnectedSpace.somePath (Units.mk0 x.u hu) 1).continuous).prodMk
      (Units.continuous_val.comp (PathConnectedSpace.somePath (Units.mk0 x.v hv) 1).continuous)
  source' := by rw [Path.source,Path.source]; rfl
  target' := by rw [Path.target,Path.target]; rfl

theorem across_mem {x : Obj} (hu : x.u ≠ 0) (hv : x.v ≠ 0) (b : Bool) (t : I) :
    across hu hv t ∈ region b := by
  cases b
  · exact Units.ne_zero (PathConnectedSpace.somePath (Units.mk0 x.v hv) 1 t)
  · exact Units.ne_zero (PathConnectedSpace.somePath (Units.mk0 x.u hu) 1 t)

theorem exit_overlap (x : Obj) (hu : x.u ≠ 0) (hv : x.v ≠ 0) :
    exitPath true ⟨x,hu⟩ = exitPath false ⟨x,hv⟩ := by
  have eq (b : Bool) (h : x ∈ region b) : atlas.segment ⟦across hu hv⟧ = exitPath b ⟨x,h⟩ := by
    have p := exit_segment b (across hu hv) h (hub_in b) (across_mem hu hv b)
    rwa [exit_hub,Category.comp_id] at p
  exact (eq true hu).symm.trans (eq false hv)

def route (x : Obj) : atlas.vertex x ⟶ atlas.vertex hub := by
  classical
  exact if hu : x.u ≠ 0 then exitPath true ⟨x,hu⟩ else exitPath false ⟨x,x.ok.resolve_left hu⟩

theorem route_eq (b : Bool) {x : Obj} (hx : x ∈ region b) :
    route x = exitPath b ⟨x,hx⟩ := by
  unfold route
  cases b
  · split
    · rename_i hu
      exact exit_overlap x hu hx
    · rfl
  · rw [dite_eq_left (show x.u ≠ 0 from hx)]

theorem coherent : CoherentNear (A:=atlas) route := by
  intro x
  obtain ⟨b,hb⟩ : ∃ b, x ∈ region b :=
    x.ok.elim (fun h => ⟨true,h⟩) (fun h => ⟨false,h⟩)
  refine ⟨region b,(region_open b).mem_nhds hb,fun y p hp => ?_⟩
  have hy : y ∈ region b := p.target ▸ hp 1
  rw [route_eq b hb,route_eq b hy]
  exact exit_segment b p hb hy hp

end Teardrop


end LeanK6.Divisibility.GeneralForms
end
