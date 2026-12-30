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

public import LeanK6.Moduli.MarkedSpheres.LocalLabels
public import LeanK6.Moduli.Stacks.Orbifolds.ClutchCanonical

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.RootSpace
open CategoryTheory LeanK6.PeriodMaps.Harmonic LeanK6.Divisibility.Orbifold
open Set Filter Topology
open scoped Classical unitInterval
open LeanK6.PeriodMaps.Spheres LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open Moduli Moduli.RootCurve
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5400
variable {m r : ℕ}

abbrev Label (m : ℕ) := LeanK6.PeriodMaps.Spheres.Discrete (Tree m)

def objCoords (c : RootCurve m r) :
    Label m × Curves m × (Index m → ℂ) × (Index m → ℂ) :=
  (c.tree,c.base,(fun i => c.coeff i),c.sectionVal)

instance objTopology : TopologicalSpace (RootCurve m r) :=
  TopologicalSpace.induced objCoords inferInstance

theorem continuous_tree :
    Continuous (fun c : RootCurve m r => (show Label m from c.tree)) :=
  (continuous_induced_dom (f:=objCoords)).fst

theorem continuous_base : Continuous (fun c : RootCurve m r => c.base) :=
  (continuous_induced_dom (f:=objCoords)).snd.fst

theorem continuous_coeff (i : Index m) :
    Continuous (fun c : RootCurve m r => (c.coeff i : ℂ)) :=
  (continuous_apply i).comp (continuous_induced_dom (f:=objCoords)).snd.snd.fst

theorem continuous_section (i : Index m) :
    Continuous (fun c : RootCurve m r => c.sectionVal i) :=
  (continuous_apply i).comp (continuous_induced_dom (f:=objCoords)).snd.snd.snd

theorem family_cont {Y : Type*} [TopologicalSpace Y] (F : Family m r Y) :
    Continuous F.atPoint := by
  apply continuous_induced_rng.mpr
  exact Continuous.prodMk
    (continuous_const.congr (fun i => (show (F.tree : Label m) = (F.atPoint i).tree from
      (F.fixed i).symm))) (F.base.prodMk ((continuous_pi F.coeff).prodMk (continuous_pi F.sections)))

variable [Fact (2 ≤ m)]

abbrev Arrows (m r : ℕ) [Fact (2 ≤ m)] := Orbifold.Arrow (RootCurve m r)

def coords (a : Arrows m r) : RootCurve m r × RootCurve m r × (Index m → ℂ) :=
  (a.src,a.tgt,a.hom.scale)

instance arrowTopology : TopologicalSpace (Arrows m r) :=
  TopologicalSpace.induced coords inferInstance

theorem cont_scale (i : Index m) : Continuous (fun a : Arrows m r => a.hom.scale i) :=
  (continuous_apply i).comp (continuous_induced_dom (f:=coords)).snd.snd

def atlas (m r : ℕ) [Fact (2 ≤ m)] : Orbifold.Atlas where
  Obj := RootCurve m r
  source := (continuous_induced_dom (f:=coords)).fst
  target := (continuous_induced_dom (f:=coords)).snd.fst
  unit := continuous_induced_rng.mpr
    (continuous_id.prodMk (continuous_id.prodMk (continuous_const (y:=fun _ => (1:ℂ)))))

def point (c : RootCurve m r) := (atlas m r).vertex c
def jump {x y : RootCurve m r} (a : x ⟶ y) : point x ⟶ point y := (atlas m r).jump a

theorem arrows_continuous {Y : Type*} [TopologicalSpace Y] {x y : Y → RootCurve m r}
    (hx : Continuous x) (hy : Continuous y) (a : ∀ u, x u ⟶ y u)
    (h : ∀ i, Continuous fun u => (a u).scale i) :
    Continuous fun u => (⟨x u,y u,a u⟩ : Arrows m r) :=
  continuous_induced_rng.mpr (hx.prodMk (hy.prodMk (continuous_pi h)))

end LeanK6.Divisibility.RootSpace
end

