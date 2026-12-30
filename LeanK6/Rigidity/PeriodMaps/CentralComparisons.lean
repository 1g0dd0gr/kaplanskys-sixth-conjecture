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

public import LeanK6.Rigidity.PeriodMaps.TrackEdge
public import LeanK6.Rigidity.PeriodMaps.ScalarPullback
public import LeanK6.Rigidity.PeriodMaps.GeneratorPaths

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1690000
set_option synthInstance.maxSize 7300
set_option synthInstance.maxHeartbeats 225000
set_option maxRecDepth 6600

/-! §§4.2–4.4. The restrictions on all raw words are obtained from
the same cocycle on the sphere. Base paths identify the cohomology
classes for changes of the initial slot and the five clutching maps.
Naturality of canonical representatives yields the edge comparisons. -/
noncomputable section
namespace LeanK6.PeriodMaps.Family
open Module
open LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators
open Canonical Atlas Pentagon FourFaces
open scoped unitInterval

variable {k : Type} [Field k] [CharZero k] {J : Type*} [Ring J] [HopfAlgebra k J]
  {ι : Type} [DecidableEq ι] [Fintype ι] {C : ι → Label k J} {T : Crossing k J}
  {p : List ι} {r : ℕ} {G : Type*} [Group G]
  {u : Period k G (Dual k (invSpace (Label.act (wordOf C p))))} {H : Type} [Group H]
  {law : BraidRelations C T p u}

variable (d : TrackRows law 3 (Four.Framed r) I) (e : TrackRows law 4 H Point)

local notation "α" => tally p
local notation "M" => RibbonOperators.merge C T
local notation "U" => RibbonOperators.glue C T
local notation "R" => cycle C T

structure CentralComparisons where
  scalar : ScalarNaturality d.rows
  generators : GeneratorPaths d
  rotation : ∀ i (hi : hits C T 3 α i),
    TrackEdge d d (R i) i (cycle_hits C T i hi) hi
      (RotationTrack C T 2 i p.length) standard.symm standard
  edge : ∀ i (hi : hits C T 4 α i) b,
    TrackEdge d e (M i b) i (merge_hits C T i hi b) hi
      (GlueTrack C T i b p.length) (parameter b) (road b).2.2

variable {d e}

def CentralComparisons.motion (c : CentralComparisons d e)
    (hs : Function.Involutive (HopfAlgebra.antipode k (A:=J)))
    (hC : ∀ i, (C i).act T.curl = 1) :=
  c.generators.motion hs hC

theorem CentralComparisons.incidence [NeZero r] (c : CentralComparisons d e)
    (hs : Function.Involutive (HopfAlgebra.antipode k (A:=J)))
    (hC : ∀ i, (C i).act T.curl = 1) :
    RawIncidence C T α u d.rows.primitive e.rows.primitive where
  rotate := by
    intro i hi x s t
    let r := (c.rotation i hi).edge (RibbonOperators.cycleRows C T 2 i)
      (RibbonOperators.cycleRows_equiv C T 2 i) (rotation_cell C T 2 i)
    have h := r.compare (d.rows.onto (R i) (cycle_hits C T i hi)) x
    exact (h s t).symm
  label := by
    intro a b f l hi x y z w
    exact scalar_pullback d.rows c.scalar _ hi (units4 C T a b f l x y z w)
      (MotionAt.flat C T a b f l x y z w (c.motion hs hC a b f l hi))
  clutch := by
    intro i hi b x
    let r := (c.edge i hi b).edge (RibbonOperators.glueRaw C T i b)
      (RibbonOperators.glueRaw_equiv C T i b) (glue_cell C T i b)
    exact r.compare (d.rows.onto (M i b) (merge_hits C T i hi b)) x

end LeanK6.PeriodMaps.Family
