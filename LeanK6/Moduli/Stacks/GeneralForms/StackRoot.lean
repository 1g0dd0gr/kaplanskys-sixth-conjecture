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

public import LeanK6.Moduli.Stacks.GeneralForms.Clutch
public import LeanK6.Moduli.Stacks.GeneralForms.StackModel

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


variable (L : LocalSystem (rootAtlas n r).Orb) (ss : L.Semisimple) (c : L.H)
    {F G : (rootAtlas m r).Orb ⥤ (rootAtlas n r).Orb} (α : F ⟶ G)
    (φ : (roots hm).StackLift (roots hn) F) (ψ : (roots hm).StackLift (roots hn) G)

include φ ψ

theorem stack_root_period {x y : (rootAtlas m r).Orb} (u : x ⟶ y) :
    ((rootCanonical hn).lift L ss c).val _ _ (G.map u) =
      L.parallel (α.app x) (((rootCanonical hn).lift L ss c).val _ _ (F.map u)) := by
  obtain ⟨x,rfl⟩ := (rootResolution hm).onto x
  obtain ⟨y,rfl⟩ := (rootResolution hm).onto y
  obtain ⟨q,rfl⟩ := (rootResolution hm).proj.map_surjective u
  have d := root_tested hn L ss c
  exact (roots hm).along_stack_period L _ d.1 α φ ψ (d.2 ()) (d.2 ()) q

include ss in
theorem stack_root_tangent (p : Labelled m r) (v : (stack r hm).K.E) :
    (roots hm).atModel (L.pull G) (L.pullH G c) (modelPoint p) v =
      L.parallel (α.app (rootPoint p.proj)) ((roots hm).atModel (L.pull F) (L.pullH F c)
        (modelPoint p) v) := by
  have d := root_tested hn L ss c
  have w := (roots hm).along_stack L _ d.1 α φ ψ (d.2 ()) (d.2 ()) (modelPoint p) v
  rwa [(rootCanonical hn).represents] at w

omit φ ψ

variable {D : Orbifold.Atlas} (M : Atlas.Family (rootAtlas m r) D (rootAtlas n r))
    {d d' : D.Obj} (γ : D.vertex d ⟶ D.vertex d')
    (f : (roots hm).StackLift (roots hn) (M.left d).induced)
    (g : (roots hm).StackLift (roots hn) (M.left d').induced)

include f g

variable {W U : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup U] [NormedSpace ℝ U]

theorem stack_root_chart (p : Labelled m r) {η : C(W,(rootAtlas n r).Obj)} {ζ : C(U,(rootAtlas n r).Obj)}
    (u : Change (rootAtlas n r) ((M.left d).onPoints.comp (source hm p)) η 0)
    (w : Change (rootAtlas n r) ((M.left d').onPoints.comp (source hm p)) ζ 0)
    (a : ChartLift (rootAtlas n r) (roots hn) η (u.φ 0))
    (k : ChartLift (rootAtlas n r) (roots hn) ζ (w.φ 0)) (v : (stack r hm).K.E) :
    restriction L ((rootCanonical hn).lift L ss c) (source hm p) (M.left d') w v =
      L.parallel ((M.vertical (rootPoint (window hm p 0).proj)).map γ)
        (restriction L ((rootCanonical hn).lift L ss c) (source hm p) (M.left d) u v) :=
  lifted_lemma_4_1 (rootTests hm) (rootTests hn) L _ (root_tested hn L ss c) _
    (ChartLift.spans (rootTests hm) (i:=()) (windowLift hm p)) M γ u w
    (fun _ => ⟨(),⟨f⟩⟩) (fun _ => ⟨(),⟨g⟩⟩) (i:=()) (j:=()) a k v

omit f g

variable {s a : ℕ} (J : Join m s n a) (hs : 2 ≤ s)

include hs hn ss in
theorem clutch_tangent {y y' : (rootAtlas s r).Orb} (q : y ⟶ y')
    (p : Labelled m r) (v : (stack r hm).K.E) :
    (roots hm).atModel (L.pull ((rootClutch J r).horizontal y'))
      (L.pullH ((rootClutch J r).horizontal y') c) (modelPoint p) v =
      L.parallel (((rootClutch J r).vertical (rootPoint p.proj)).map q)
        ((roots hm).atModel (L.pull ((rootClutch J r).horizontal y))
          (L.pullH ((rootClutch J r).horizontal y) c) (modelPoint p) v) := by
  obtain ⟨u,rfl⟩ := (rootResolution hs).onto y
  obtain ⟨w,rfl⟩ := (rootResolution hs).onto y'
  exact clutch_model_transport hm hn L ss c J hs (q:=u.lift) (q':=w.lift) q p v


end LeanK6.Divisibility.GeneralForms
end
