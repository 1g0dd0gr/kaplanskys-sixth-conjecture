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

public import LeanK6.Rigidity.BoundaryForms.Forms
public import LeanK6.Moduli.MarkedSpheres.ChartMap

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 7800
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 6500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.Divisibility.Orbifold

namespace LeanK6.Divisibility.RootForms
open Cochain Canonical Moduli Elliptic Topology Filter BoundaryRigidity
open scoped RealInnerProductSpace ContDiff
attribute [local instance] InnerProductSpace.complexToReal
open LeanK6.PeriodMaps.Sphere.Geo.Latitude

variable {m r : ℕ} [NeZero r] (hm : 2 ≤ m) (L : LocalSystem (rootAtlas m r).Orb)
    (ss : L.Semisimple) (a : L.H) {C : Tree m} {p : Labelled m r} (P : Patch C p)

def inChart : Tangent.RealMap C.Data (L.fiber (rootPoint p.proj)) :=
  P.differential hm (lifted hm L a p)

theorem chart_coefficients (v : C.Data) :
    ClosedHermitianForm.coords _ (inChart hm L a P v) =
      fderiv ℝ (fun z => ClosedHermitianForm.coords _ (lifted hm L a p ((P.window hm).symm z) p))
        (Chart.origin C) v :=
  P.in_data hm _ _

include ss

theorem chart_lift (v : C.Data) :
    inChart hm L a P v = atLift hm L a p ((P.tangent hm).symm v) :=
  P.in_patch hm (regular hm L ss a p) v

theorem chart_field (v : C.Data) :
    inChart hm L a P v = baseField hm L a p.proj (fromLift hm p ((P.tangent hm).symm v)) :=
  (chart_lift hm L ss a P v).trans (field_lift hm L ss a p _).symm

theorem chart_vanishes : (∀ {C : Tree m} {p : Labelled m r} (P : Patch C p) (v : C.Data),
    inChart hm L a P v = 0) ↔ a = 0 := by
  rw [← atLift_zero_iff hm L ss a]
  refine ⟨fun h p v => ?_,fun h _ _ P v => (chart_lift hm L ss a P v).trans (h _ _)⟩
  obtain ⟨P⟩ := Patch.exists_at p
  exact (P.in_cover hm (regular hm L ss a p) v).trans (h P _)

theorem change_chart (g : Twisted m r) {D : Tree m} (Q : Patch D (g • p)) (v : C.Data) :
    inChart hm L a Q (fderiv ℝ (Patch.express hm hm (fun x => g • x) P Q) (Chart.origin C) v) =
      L.T ((rootModel hm).map (modelEdge (g • p) p g)) (inChart hm L a P v) := by
  rw [Patch.derivative_map (f:=fun x => g • x) (deck_hol hm g) P Q,chart_lift hm L ss,
    ContinuousLinearEquiv.symm_apply_apply,chart_lift hm L ss]
  exact transition hm L ss a g _ _ rfl _

theorem chart_jump {D : Tree m} {q : Labelled m r} (Q : Patch D q)
    (g : Gauge m r) (e : rotate g p.proj = q.proj) (v : C.Data) :
    inChart hm L a Q (fderiv ℝ (fun z => D.coordinates
      (rotate g ((P.window hm).symm z).proj)) (Chart.origin C) v) =
      L.T (rootJump g e) (inChart hm L a P v) := by
  let k := root_paths hm q p (rootJump g e)
  have hk : k • p = q := (root_jump_lift hm q p g e).2
  have ht : turns m r k = g := (root_jump_lift hm q p g e).1
  have aux : ∀ (q : Labelled m r) (_ : k • p = q) (Q : Patch D q),
      fderiv ℝ (fun z => D.coordinates (rotate g ((P.window hm).symm z).proj))
          (Chart.origin C) v = Q.tangent hm (deckDirection hm k p ((P.tangent hm).symm v)) := by
    rintro _ rfl Q
    have aeq : (fun z => D.coordinates (rotate g ((P.window hm).symm z).proj)) =
        Patch.express hm hm (fun x => k • x) P Q := by
      funext z
      rw [Patch.express,Q.window_coord,←ht,rotate_turns]
    rw [aeq]
    exact Patch.derivative_map (f:=fun x => k • x) (deck_hol hm k) P Q v
  rw [aux q hk Q,chart_lift hm L ss,ContinuousLinearEquiv.symm_apply_apply,chart_lift hm L ss]
  exact jump_tangent hm L ss a q p g e _

end LeanK6.Divisibility.RootForms
end

