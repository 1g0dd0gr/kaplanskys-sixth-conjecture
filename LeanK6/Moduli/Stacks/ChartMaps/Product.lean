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

public import LeanK6.Moduli.Stacks.ChartMaps.Analytic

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


def pair (A R : Orbifold.Atlas) (u : Orbifold.Arrow (A.Obj × R.Obj)) :
    Orbifold.Arrow A.Obj × Orbifold.Arrow R.Obj :=
  (⟨u.src.1,u.tgt.1,u.hom.1⟩,⟨u.src.2,u.tgt.2,u.hom.2⟩)

local instance arrowTopology (A R : Orbifold.Atlas) :
    TopologicalSpace (Orbifold.Arrow (A.Obj × R.Obj)) :=
  TopologicalSpace.induced (pair A R) inferInstance

def product (A R : Orbifold.Atlas) : Orbifold.Atlas where
  Obj := A.Obj × R.Obj
  arrows := TopologicalSpace.induced (pair A R) inferInstance
  source := (A.source.prodMap R.source).comp (continuous_induced_dom (f:=pair A R))
  target := (A.target.prodMap R.target).comp (continuous_induced_dom (f:=pair A R))
  unit := continuous_induced_rng.mpr (A.unit.prodMap R.unit)

def coordinate (A R : Orbifold.Atlas) : A.Family R (product A R) where
  base := 𝟭 _
  objects := continuous_id
  arrows := continuous_induced_rng.mpr continuous_id

instance [LocallyPathConnectedSpace A.Obj] [LocallyPathConnectedSpace R.Obj] :
    LocallyPathConnectedSpace (product A R).Obj :=
  inferInstanceAs (LocallyPathConnectedSpace (A.Obj × R.Obj))

open Uniformization GeneralForms
open scoped ContDiff RealInnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal

theorem locally (D : Normal A) : LocallyPathConnectedSpace A.Obj := by
  refine ⟨fun x => ⟨fun V => ?_⟩⟩
  constructor
  · intro h
    have m : (D.c x) ⁻¹' V ∈ 𝓝 0 :=
      (D.c x).continuous.continuousAt (x:=0) (U:=V) (by rwa [D.centre])
    obtain ⟨r,pos,sub⟩ := Metric.mem_nhds_iff.mp
      (inter_mem (Metric.ball_mem_nhds 0 (D.pos x)) m)
    have a := Metric.mem_ball_self (x:=(0:D.E)) pos
    refine ⟨D.c x '' Metric.ball 0 r,⟨(D.image_coord x _ (fun _ k => (sub k).1)
      Metric.isOpen_ball).mem_nhds ⟨0,a,D.centre x⟩,?_⟩,?_⟩
    · exact ((convex_ball _ _).isPathConnected ⟨0,a⟩).image (D.c x).continuous
    · exact Set.image_subset_iff.mpr fun _ k => (sub k).2
  · rintro ⟨S,⟨h,_⟩,k⟩
    exact mem_of_superset h k

end LeanK6.Divisibility.ChartMaps
end

