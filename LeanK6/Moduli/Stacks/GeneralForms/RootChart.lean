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

public import LeanK6.Moduli.Stacks.GeneralForms.Roots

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

open Spheres Moduli Cochain
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude

variable {m n r : ℕ} [NeZero r] (hm : 2 ≤ m) (hn : 2 ≤ n)

local notation "Ω" => stack r hm

def project {V : Type} [TopologicalSpace V] (γ : C(V,Labelled m r)) :
    C(V,(rootAtlas m r).Obj) :=
  (Action.chartHomeo (rooted m r)).symm.toContinuousMap.comp ((rootForget m r).comp γ)

include hm in
theorem project_edge {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (γ : C(V,Labelled m r)) (x y : V) :
    (chart (A:=rootAtlas m r) (project γ)).edge x y =
      (rootModel hm).map (modelEdge (γ x) (γ y) 1) := by
  apply (root_paths hm (γ x) (γ y)).injective
  rw [root_model_map]
  exact root_segment_one hm ⟦(Path.segment x y).map γ.continuous⟧

variable (p : Labelled m r)

theorem exists_window : ∃ ξ : C((Ω).K.E,Labelled m r), (ξ : (Ω).K.E → Labelled m r) =ᶠ[𝓝 0]
    (Ω).K.c p :=
  continuous_germ (Metric.ball_mem_nhds 0 ((Ω).K.pos p)) ((Ω).K.cont p)

def window : C((Ω).K.E,Labelled m r) := (exists_window hm p).choose

theorem window_eq : (window hm p : (Ω).K.E → Labelled m r) =ᶠ[𝓝 0] (Ω).K.c p :=
  (exists_window hm p).choose_spec

theorem window_center : window hm p 0 = p := (window_eq hm p).self_of_nhds.trans ((Ω).K.centre p)

abbrev source : C((Ω).K.E,(rootAtlas m r).Obj) := project (window hm p)

def windowLift : ChartLift (rootAtlas m r) (roots hm) (source hm p) 0 where
  origin := modelPoint (window hm p 0)
  φ := id
  centre := rfl
  regular := differentiableAt_id
  base := 𝟙 _
  lift := by
    filter_upwards [window_eq hm p] with y hy
    have step (q : Labelled m r) (e : window hm p y = q) :
        ∃ g : source hm p y ⟶ (rootAtlas m r).point ((rootModel hm).obj (modelPoint q)),
          (chart (A:=rootAtlas m r) (source hm p)).edge 0 y ≫ (rootAtlas m r).jump g =
            (rootAtlas m r).jump (𝟙 (source hm p 0)) ≫
            (rootModel hm).map (modelEdge (window hm p 0) q 1) := by
      subst q
      refine ⟨𝟙 _,?_⟩
      erw [Atlas.jump_id,Atlas.jump_id,Category.comp_id,Category.id_comp]
      exact project_edge hm _ _ _
    exact step _ (hy.trans (by rw [window_center]; rfl))

variable (E : LocalSystem (rootAtlas m r).Orb) (ss : E.Semisimple) (z : E.H)

theorem root_chart_regular :
    (chart (A:=rootAtlas m r) (source hm p)).RegularAt E ((rootCanonical hm).lift E ss z) 0 :=
  ((windowLift hm p).form E _ (root_tested hm E ss z).1 ((root_tested hm E ss z).2 ())).1

theorem root_chart_value (v : (Ω).K.E) :
    (chart (A:=rootAtlas m r) (source hm p)).form E ((rootCanonical hm).lift E ss z) 0 v =
      (roots hm).atModel E z (modelPoint (window hm p 0)) v := by
  have e := ((windowLift hm p).form E _ (root_tested hm E ss z).1
    ((root_tested hm E ss z).2 ())).2 v
  have t : (rootAtlas m r).jump (windowLift hm p).base = 𝟙 _ :=
    (rootAtlas m r).jump_id _
  have w : fderiv ℝ (windowLift hm p).φ 0 v = v := by
    change fderiv ℝ (id : (Ω).K.E → _) 0 v = v
    rw [fderiv_id]; rfl
  erw [t,E.id,w] at e
  exact e.trans ((roots hm).atModel_eq E z _ (root_model_admissible hm) ss v)


end LeanK6.Divisibility.GeneralForms
end
