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

public import LeanK6.Moduli.Stacks.GeneralForms.RootChart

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

variable {F : (rootAtlas m r).Map (rootAtlas n r)}
    (φ : (roots hm).Lift (roots hn) F.induced) (p : Labelled m r)

def imagePoint : Labelled n r := φ.map.map p

theorem chart_image_point :
    F.onPoints ((Action.chartHomeo (rooted m r)).symm p.proj) =
      (Action.chartHomeo (rooted n r)).symm (imagePoint hm hn φ p).proj :=
  congrArg (fun f : Point (labelled m r) ⥤ (rootAtlas n r).Orb => (rootAtlas n r).point (f.obj (modelPoint p))) φ.square.symm

theorem change_exists :
    ∃ f : Change (rootAtlas n r) (F.onPoints.comp (source hm p))
      (source hn (imagePoint hm hn φ p)) 0,
      f.φ 0 = 0 ∧ f.tangent = BoundaryRigidity.Tangent.direction
        (s:=stack r hm) (t:=stack r hn) (f:=φ.map.map) φ.hol p := by
  let k := (φ.hol p).choose
  obtain ⟨hd,h0,eq⟩ := (φ.hol p).choose_spec
  obtain ⟨U,hu,hk⟩ := hd.contDiffOn (m:=1) (by simp) (by simp)
  have eq' : ∀ᶠ z in 𝓝 0, F.onPoints (source hm p z) =
      source hn (imagePoint hm hn φ p) (k z) := by
    have sm : Tendsto k (𝓝 0) (𝓝 0) := h0 ▸ hd.continuousAt
    have target := sm.eventually (window_eq hn (imagePoint hm hn φ p))
    filter_upwards [eq,window_eq hm p,target] with z hz ht hs
    change F.onPoints ((Action.chartHomeo (rooted m r)).symm (window hm p z).proj) =
      (Action.chartHomeo (rooted n r)).symm (window hn (imagePoint hm hn φ p) (k z)).proj
    rw [chart_image_point hm hn φ,ht,hs]
    exact congrArg (fun t : Labelled n r => (Action.chartHomeo (rooted n r)).symm t.proj) hz
  refine ⟨Change.strict (F.onPoints.comp (source hm p)) _ _ k U hu hk.continuousOn
    ((hd.differentiableAt (by simp)).restrictScalars ℝ) eq',h0,rfl⟩

def change : Change (rootAtlas n r) (F.onPoints.comp (source hm p))
    (source hn (imagePoint hm hn φ p)) 0 :=
  (change_exists hm hn φ p).choose

theorem image_origin : (change hm hn φ p).φ 0 = 0 := (change_exists hm hn φ p).choose_spec.1

theorem image_tangent : (change hm hn φ p).tangent = BoundaryRigidity.Tangent.direction
    (s:=stack r hm) (t:=stack r hn) (f:=φ.map.map) φ.hol p :=
  (change_exists hm hn φ p).choose_spec.2

def target_chart : ChartLift (rootAtlas n r) (roots hn) (source hn (imagePoint hm hn φ p))
    ((change hm hn φ p).φ 0) :=
  (image_origin hm hn φ p).symm ▸ windowLift hn (imagePoint hm hn φ p)

variable (E : LocalSystem (rootAtlas n r).Orb) (ss : E.Semisimple) (z : E.H)

abbrev rootPull :=
  restriction E ((rootCanonical hn).lift E ss z) (source hm p) F (change hm hn φ p)

theorem root_pull_model (v : (stack r hm).K.E) :
    rootPull hm hn φ p E ss z v =
      (roots hm).atModel (E.pull F.induced) (E.pullH F.induced z) (modelPoint (window hm p 0)) v := by
  have h := root_tested hn E ss z
  have a := (rootNormalized hm).descend_map (rootNormalized hn) φ.square
    (Point.admissible theory (stack r hm) φ.hol)
  have q := pull_chart F (source hm p) E _ (change hm hn φ p) h.1
    ((target_chart hm hn φ p).form E _ h.1 (h.2 ())).1
  have w := root_chart_value hm p (E.pull F.induced) (a.semisimple E ss) (E.pullH F.induced z) v
  erw [a.pull E ss z] at w
  exact (q.2 v).symm.trans w


end LeanK6.Divisibility.GeneralForms
end
