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

public import LeanK6.Moduli.RootStacks.Atlases.Inverse
public import LeanK6.Moduli.Stacks.LocalCharts.Maps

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
variable {m r : ℕ} [NeZero r] [Fact (2 ≤ m)]

open Presentations GeneralForms
local notation "hm" => (Fact.out : 2 ≤ m)

theorem to_charted : Charted (toCurves (m:=m) (r:=r)) := fun _ _ _ h => to_vertical h

theorem from_charted : Charted (fromCurves (m:=m) (r:=r)) := fun _ _ _ h => from_vertical h

theorem from_admissible : (canonical m r).Admissible (rootCanonical hm) fromCurves := by
  have h : ∀ E ss c, Normalized E ((rootCanonical (r:=r) hm).lift E ss c) :=
    fun E ss c => (root_tested hm E ss c).1
  apply (presents m r).reflect _ h from_charted
  have k := adjust h (root_model_admissible hm)
    (Presentations.reverse (before (rootModel hm) rootComparison))
  change (labelCanonical hm).Admissible (rootCanonical (r:=r) hm)
    ((rootModel hm ⋙ toCurves) ⋙ fromCurves) at k
  rw [to_square] at k
  exact k

theorem from_representative (E : LocalSystem (rootAtlas m r).Orb) (ss : E.Semisimple) (c : E.H) :
    (canonical m r).lift (E.pull fromCurves) (from_admissible.semisimple E ss)
      (E.pullH fromCurves c) =
    E.pullZ fromCurves ((rootCanonical hm).lift E ss c) :=
  from_admissible.pull E ss c

theorem to_representative (E : LocalSystem (atlas m r).Orb) (ss : E.Semisimple) (c : E.H) :
    (rootCanonical hm).lift (E.pull toCurves) (to_admissible.semisimple E ss)
      (E.pullH toCurves c) =
    E.pullZ toCurves ((canonical m r).lift E ss c) :=
  to_admissible.pull E ss c

def atRoot (x : Stable m r) : fromCurves.obj (toCurves.obj (rootPoint x)) ⟶ rootPoint x :=
  rootComparison.arrows.app (rootPoint x)

theorem atRoot_vertical (x : Stable m r) : Vertical (atRoot x) :=
  rootComparison.jump (rootPoint x)

theorem pull_back (E : LocalSystem (rootAtlas m r).Orb) (ss : E.Semisimple) (c : E.H)
    {x y : (rootAtlas m r).Orb} (p : x ⟶ y) :
    ((rootCanonical hm).lift E ss c).val _ _ p =
      E.parallel (x:=fromCurves.obj (toCurves.obj x)) (rootComparison.arrows.app x)
        (((canonical m r).lift (E.pull fromCurves) (from_admissible.semisimple E ss)
          (E.pullH fromCurves c)).val (toCurves.obj x) (toCurves.obj y) (toCurves.map p)) := by
  rw [from_representative E ss c]
  have t := rootComparison.cocycle E _ (root_tested hm E ss c).1
  exact congrArg (fun b => b.val _ _ p) t

theorem curve_zero (E : LocalSystem (rootAtlas m r).Orb) (ss : E.Semisimple) (c : E.H) :
    (canonical m r).lift (E.pull fromCurves) (from_admissible.semisimple E ss)
      (E.pullH fromCurves c) = 0 ↔ c = 0 := by
  constructor
  · intro h
    have e : (rootCanonical hm).lift E ss c = 0 := by
      apply Subtype.ext
      funext x y p
      have g := pull_back E ss c p
      rw [h] at g
      exact g.trans (map_zero _)
    rw [← (rootCanonical hm).represents E ss c,e,map_zero]
  · rintro rfl
    rw [map_zero,map_zero]

theorem root_zero (E : LocalSystem (atlas m r).Orb) (ss : E.Semisimple) (c : E.H) :
    (rootCanonical hm).lift (E.pull toCurves) (to_admissible.semisimple E ss)
      (E.pullH toCurves c) = 0 ↔ c = 0 := by
  rw [to_representative E ss c]
  constructor
  · intro h
    have e : (canonical m r).lift E ss c = 0 :=
      vertical_injective curveComparison E (tested E ss c).1 (by intro x y g; rfl)
        (h.trans (map_zero _).symm)
    rw [← (canonical m r).represents E ss c,e,map_zero]
  · rintro rfl
    rw [map_zero,map_zero]

end LeanK6.Divisibility.RootSpace
end

