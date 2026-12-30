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

public import LeanK6.Rigidity.Pentagon.Rotation
public import LeanK6.Rigidity.BoundaryForms.Filling
public import LeanK6.Rigidity.Boundary.Pentagon

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 7800
set_option synthInstance.maxHeartbeats 190000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.Divisibility.Orbifold

namespace LeanK6.Divisibility.RootForms.Refinement
open LeanK6.PeriodMaps.Family
open Module InvariantIntegral FourFaces Canonical Cochain Pentagon
open LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators LeanK6.ColoredSpheres.Bar
open LeanK6.Statements.Boundary LeanK6.TraceBounds.AntipodeTrace Unpack
open DiskBraids DiskBraids.Cable Moduli BoundaryRigidity
open scoped unitInterval TensorProduct CategoryTheory.Prod

local notation "h₃" => (by decide : 2 ≤ 3)
local notation "h₄" => (by decide : 2 ≤ 4)

def route (r : ℕ) [NeZero r] : Fin 5 → Twisted 3 r →* Twisted 4 r
  | 0 => (outerSide (spheres r) 0 (by decide)).hom
  | 1 => (outerSide (spheres r) 1 (by decide)).hom
  | 2 => (outerSide (spheres r) 2 (by decide)).hom
  | 3 => (innerSide (spheres r) 0 (by decide)).hom
  | 4 => (innerSide (spheres r) 1 (by decide)).hom.comp (turnFour r)

def rise (r : ℕ) [NeZero r] (a : ℕ) (ha : a < 3) :
    Slice h₃ h₄ (outerSide (spheres r) a ha).hom :=
  Slice.outside (Join.mk (t := 3) (s := 2) (n := 4) (by decide) ha (by decide))
    h₃ le_rfl h₄ (spheres r).point

def sink (r : ℕ) [NeZero r] (a : ℕ) (ha : a < 2) :
    Slice h₃ h₄ (innerSide (spheres r) a ha).hom :=
  Slice.inside (Join.mk (t := 2) (s := 3) (n := 4) (by decide) ha (by decide))
    le_rfl h₃ h₄ (spheres r).point

def side (r : ℕ) [NeZero r] : (b : Fin 5) → Slice h₃ h₄ (route r b)
  | 0 => rise r 0 (by decide)
  | 1 => rise r 1 (by decide)
  | 2 => rise r 2 (by decide)
  | 3 => sink r 0 (by decide)
  | 4 => (turnSlice h₃ r).comp (sink r 1 (by decide))

variable {r : ℕ} [NeZero r]

theorem rise_lift (a : ℕ) (ha : a < 3) (x : Labelled 3 r) :
    (rise r a ha).lift x = (spheres r).glue (s := 2) (t := 3) (n := 4)
      (by decide) ha x (spheres r).point :=
  (congrFun (congrFun (glued_eq r (t := 3) (s := 2) (n := 4)
    (by decide) ha (by decide)) x) (spheres r).point).symm

theorem sink_lift (a : ℕ) (ha : a < 2) (x : Labelled 3 r) :
    (sink r a ha).lift x = (spheres r).glue (s := 3) (t := 2) (n := 4)
      (by decide) ha (spheres r).point x :=
  (congrFun (congrFun (glued_eq r (t := 2) (s := 3) (n := 4)
    (by decide) ha (by decide)) (spheres r).point) x).symm

theorem along (b : Fin 5) (z : unitInterval) :
    (side r b).lift ((chambers r).chamber (parameter b z)) =
      (chambers r).pentagon ((road b).2.2 z) := by
  fin_cases b
  · exact (rise_lift 0 (by decide) _).trans ((chambers r).side_ea z).symm
  · exact (rise_lift 1 (by decide) _).trans ((chambers r).side_ab z).symm
  · exact (rise_lift 2 (by decide) _).trans ((chambers r).side_bc z).symm
  · exact (sink_lift 0 (by decide) _).trans ((chambers r).side_cd z).symm
  · exact (sink_lift 1 (by decide) (turnover ((chambers r).chamber (parameter 4 z)))).trans
      ((chambers r).side_de z).symm

theorem route_skip (b : Fin 4) : route r b.castSucc = band r (skip_cuts 3 (b.val+1)) := by
  fin_cases b
  · exact outerSide_hom (M := spheres r) 0 (by decide)
  · exact outerSide_hom (M := spheres r) 1 (by decide)
  · exact outerSide_hom (M := spheres r) 2 (by decide)
  · exact innerSide_hom (M := spheres r)

variable {J : Type*} [Ring J] [HopfAlgebra ℂ J]
  {ι : Type} [DecidableEq ι] {C : ι → Label ℂ J} {T : Crossing ℂ J} {p : List ι}
  {i : (pieces C T 4).index} (hi : hits C T 4 (tally p) i)

theorem merged (b : Fin 4) :
    (centralHom hi r).comp (route r b.castSucc) = centralHom (merge_hits C T i hi b.castSucc) r := by
  have e (l : ℕ) (hl : l ≤ 3) (h : hits C T 3 (tally p) (RibbonOperators.adjIndex C T 3 i l)) :
      (centralHom hi r).comp (band r (skip_cuts 3 (l+1))) = centralHom h r := by
    apply band_unique
    intro a d had hd
    have s := skip_cuts 3 (l+1)
    rw [MonoidHom.comp_apply,band_geo s had hd,centralHom,
      band_geo _ (s.mono a d had hd) ((s.le hd le_rfl).trans s.last),
      cut_adj C T 3 i l hl a (by omega),cut_adj C T 3 i l hl d (by omega)]
  rw [route_skip]
  fin_cases b
  · exact e 0 (by decide) (merge_hits C T i hi 0)
  · exact e 1 (by decide) (merge_hits C T i hi 1)
  · exact e 2 (by decide) (merge_hits C T i hi 2)
  · exact e 3 (by decide) (merge_hits C T i hi 3)

def refined (F : Central h₄ hi r) (b : Fin 4) :
    Central h₃ (merge_hits C T i hi b.castSucc) r :=
  ((side r b.castSucc).comp F).change (merged hi b)

end LeanK6.Divisibility.RootForms.Refinement
end
