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

public import LeanK6.Moduli.Stacks.GeneralForms.Chart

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

variable {V W U : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup U] [NormedSpace ℝ U]
variable {A B D : Orbifold.Atlas}

theorem segment_small {s : Set V} {x : V} (h : s ∈ 𝓝 x) :
    ∀ᶠ y in 𝓝 x, Set.range (Path.segment x y) ⊆ s := by
  obtain ⟨ε,hε,sub⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [Metric.ball_mem_nhds x hε] with y hy
  rw [Path.range_segment]
  exact ((convex_ball x ε).segment_subset (mem_ball_self hε) hy).trans sub

structure Change (A : Orbifold.Atlas) (ξ : C(V,A.Obj)) (η : C(W,A.Obj)) (x : V) where
  U : Set V
  near : U ∈ 𝓝 x
  φ : V → W
  cont : ContinuousOn φ U
  diff : DifferentiableAt ℝ φ x
  arrow : ∀ z ∈ U, ξ z ⟶ η (φ z)
  continuous : Continuous (fun z : U => (⟨ξ z,η (φ z),arrow z z.property⟩ : Orbifold.Arrow A.Obj))

namespace Change

variable {ξ : C(V,A.Obj)} {η : C(W,A.Obj)} {x : V} (f : Change A ξ η x)

def base : ξ x ⟶ η (f.φ x) := f.arrow x (mem_of_mem_nhds f.near)

def tangent : V →L[ℝ] W := fderiv ℝ f.φ x

theorem square {y : V} (p : Path x y) (hp : Set.range p ⊆ f.U) (hy : y ∈ f.U) :
    (chart (A:=A) ξ).edge x y ≫ A.jump (f.arrow y hy) =
      A.jump f.base ≫ (chart (A:=A) η).edge (f.φ x) (f.φ y) := by
  let r : Path (⟨x,mem_of_mem_nhds f.near⟩ : f.U) ⟨y,hy⟩ :=
    ⟨⟨fun t => ⟨p t,hp ⟨t,rfl⟩⟩,p.continuous.subtype_mk _⟩,Subtype.ext p.source,Subtype.ext p.target⟩
  let q := p.map' (f.cont.mono hp)
  rw [chart_edge ξ p,chart_edge η q]
  exact A.square (r.map f.continuous)

variable (E : LocalSystem A.Orb) (b : E.Z) (h : Normalized E b)
include h

theorem transition :
    ∀ᶠ y in 𝓝 x, (chart (A:=A) ξ).potential E b x y =
      E.T (A.jump f.base) ((chart (A:=A) η).potential E b (f.φ x) (f.φ y)) := by
  filter_upwards [segment_small f.near,f.near] with y hy hy'
  have k := congrArg (b.val _ _) (f.square _ hy hy')
  erw [b.property,b.property,h,h,map_zero,add_zero,zero_add] at k
  exact k

theorem pull (hd : (chart (A:=A) η).RegularAt E b (f.φ x)) :
    (chart (A:=A) ξ).RegularAt E b x ∧ ∀ v,
      (chart (A:=A) ξ).form E b x v =
        E.T (A.jump f.base) ((chart (A:=A) η).form E b (f.φ x) (f.tangent v)) := by
  obtain ⟨d,e⟩ := Regular.pre hd rfl f.diff
  obtain ⟨d',e'⟩ := d.map (E.T (A.jump f.base)) (g := (chart (A:=A) ξ).potential E b x)
    (f.transition E b h)
  exact ⟨d',fun v => (e' v).trans (congrArg (E.T _) (e v))⟩

theorem natural (hd : (chart (A:=A) η).RegularAt E b (f.φ x)) (v : V) :
    (chart (A:=A) η).form E b (f.φ x) (f.tangent v) =
      E.parallel (A.jump f.base) ((chart (A:=A) ξ).form E b x v) := by
  rw [(f.pull E b h hd).2,E.parallel_T]

end Change

variable (F : A.Map B) (ξ : C(V,A.Obj)) (E : LocalSystem B.Orb) (b : E.Z)

theorem mapped_potential (x : V) :
    ((chart (A:=A) ξ).map F.induced).potential E b x =
      (chart (A:=B) (F.onPoints.comp ξ)).potential E b x :=
  funext fun y => congrArg (b.val _ _) (chart_image F ξ x y)

theorem pull_chart {η : C(W,B.Obj)} {x : V} (f : Change B (F.onPoints.comp ξ) η x)
    (h : Normalized E b) (hd : (chart (A:=B) η).RegularAt E b (f.φ x)) :
    ((chart (A:=A) ξ).map F.induced).RegularAt E b x ∧ ∀ v,
      ((chart (A:=A) ξ).map F.induced).form E b x v =
        E.T (B.jump f.base) ((chart (A:=B) η).form E b (f.φ x) (f.tangent v)) := by
  unfold Plot.RegularAt Plot.form
  rw [mapped_potential]
  exact f.pull E b h hd


end LeanK6.Divisibility.GeneralForms
end
