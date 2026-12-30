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

public import LeanK6.Moduli.Stacks.GeneralForms.Along
public import LeanK6.Moduli.Stacks.Orbifolds.ClutchSmooth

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

def roots : Test (rootAtlas m r).Orb := ⟨labelled m r,stack r hm,rootModel hm⟩

def rootTests (hm : 2 ≤ m) (_ : Unit) : Test (rootAtlas m r).Orb := roots hm

theorem root_spans : Spans (rootTests (r:=r) hm) := by
  have : (rootTests (r:=r) hm ()).map.Full := inferInstanceAs (rootModel (r:=r) hm).Full
  exact spans_of_full (rootTests hm) () (rootResolution hm).onto

variable (L : LocalSystem (rootAtlas n r).Orb) (ss : L.Semisimple) (c : L.H)
  {F G : (rootAtlas m r).Orb ⥤ (rootAtlas n r).Orb} (α : F ⟶ G)

theorem root_tested : Tested (rootTests hn) L ((rootCanonical hn).lift L ss c) := by
  refine ⟨?_,fun _ => (roots hn).canonical L (root_model_admissible hn) ss c⟩
  intro x y g
  exact root_integral_jump hn L ss c g.val g.property

include ss in
theorem root_along (φ : (roots hm).Lift (roots hn) F) (ψ : (roots hm).Lift (roots hn) G)
    (p : Labelled m r) (v : (stack r hm).K.E) :
    (roots hm).atModel (L.pull G) (L.pullH G c) (modelPoint p) v =
      L.parallel (α.app (rootPoint p.proj)) ((roots hm).atModel (L.pull F) (L.pullH F c)
        (modelPoint p) v) :=
  (roots hm).along_hol (modelPoint p) L c α (Q:=roots hn) (k:=rootCanonical hn) (root_model_admissible hn) φ ψ v ss

theorem root_period (φ : (roots hm).Lift (roots hn) F) (ψ : (roots hm).Lift (roots hn) G)
    {x y : (rootAtlas m r).Orb} (u : x ⟶ y) :
    ((rootCanonical hn).lift L ss c).val _ _ (G.map u) =
      L.parallel (α.app x) (((rootCanonical hn).lift L ss c).val _ _ (F.map u)) := by
  obtain ⟨x,rfl⟩ := (rootResolution hm).onto x
  obtain ⟨y,rfl⟩ := (rootResolution hm).onto y
  obtain ⟨q,rfl⟩ := (rootResolution hm).proj.map_surjective u
  have d := (root_tested hn L ss c).2 ()
  exact (roots hm).transport L _ α ((roots hm).lift_harmonic _ L _ φ d)
    ((roots hm).lift_harmonic _ L _ ψ d) q

variable {Y : Type} [Groupoid.{0} Y] (E : LocalSystem Y) (tt : E.Semisimple) (z : E.H)
    {k : Representatives Y} {u w : (rootAtlas m r).Orb ⥤ Y}
    (hu : (rootCanonical hm).Admissible k u) (hw : (rootCanonical hm).Admissible k w)
    (τ : u ⟶ w)

include tt hu hw in
theorem root_transport (p : Labelled m r) (v : (stack r hm).K.E) :
    (roots hm).atModel (E.pull w) (E.pullH w z) (modelPoint p) v =
      E.parallel (τ.app (rootPoint p.proj)) ((roots hm).atModel (E.pull u) (E.pullH u z)
        (modelPoint p) v) :=
  (roots hm).along (modelPoint p) (root_model_admissible hm) E tt z hu hw τ v


end LeanK6.Divisibility.GeneralForms
end
