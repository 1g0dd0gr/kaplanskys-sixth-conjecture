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

public import LeanK6.Rigidity.DiskTransport.Operators
public import LeanK6.Rigidity.DiskTransport.Nodes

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
open Cochain Canonical Moduli Elliptic Topology Filter
open scoped RealInnerProductSpace ContDiff
attribute [local instance] InnerProductSpace.complexToReal
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open scoped CategoryTheory.Prod

open LeanK6.PeriodMaps.Family
open Module InvariantIntegral FourFaces Canonical Cochain Pentagon
open LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators LeanK6.ColoredSpheres.Bar
open LeanK6.Statements.Boundary LeanK6.TraceBounds.AntipodeTrace Unpack
open DiskBraids DiskBraids.Cable Moduli BoundaryRigidity
open scoped unitInterval TensorProduct
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open scoped CategoryTheory.Prod

namespace Slots

variable {J : Type*} [Ring J] [HopfAlgebra ℂ J]
  {ι : Type} [DecidableEq ι] {C : ι → Label ℂ J} {T : Crossing ℂ J} {p : List ι}
  {G : Type} [Group G]
  {u : Period ℂ G (Dual ℂ (invSpace (Label.act (wordOf C p))))}
  {law : BraidRelations C T p u} {r : ℕ} [NeZero r] (D : DiskLaw law r)
  (sem : Semisimple (u.T.comp D.disk)) {m : ℕ} (hm : 2 ≤ m)
  {i : (pieces C T m).index} (hi : hits C T m (tally p) i)
variable (c : Arrival C T p m i)


local notation "W" => invSpace (Action.src (multiAction C T m) i)
local notation "A" => multiAction C T m
local notation "V" => invSpace (Label.act (wordOf C p))
local notation "L" => Pieces.leaf (pieces C T m) i

include hi in
theorem marked_change {g : Twisted (p.length-1) r}
    (h : Change (DiskInterval (cut C T m i) m) (p.length-1) r g) :
    orderedMark D c g ∈ ribbonMoves c u := by
  obtain ⟨a,b,hab,hb,e,j,rfl⟩ := h.power
  rw [map_zpow]
  refine Subgroup.zpow_mem _ ?_ j
  change D.at c.braid (band r (outside_cuts p.length) (geo r (p.length-1) a b)) ∈ _
  rw [band_geo _ hab hb]
  rcases e with hx | ⟨rfl,hx⟩
  · exact inside_action D c hab.le hx
  · have hlen : b ≤ p.length := by omega
    change D.at c.braid (geo r p.length 0 b) ∈ _
    rw [D.at_complement c.braid hlen]
    exact inside_action D c hlen ⟨m,by omega,hx,by rw [cut_last,hit_length m hi]⟩

include hi in
theorem marked_move {g : Twisted (p.length-1) r}
    (h : g ∈ Supported (DiskInterval (cut C T m i) m) (p.length-1) r) :
    orderedMark D c g ∈ ribbonMoves c u := by
  have e : Subgroup.closure {x | Change (DiskInterval (cut C T m i) m) (p.length-1) r x} ≤
      (ribbonMoves c u).comap (orderedMark D c) := by
    rw [Subgroup.closure_le]
    exact fun _ hx => marked_change D hi c hx
  exact e (supported_changes h)

variable {d d' : Complements C T m i r} (γ : d ⟶ d')
  (x : Labelled m r)

theorem disk_braid :
    orderedMark D c ((centralFamily hm hi r).motion γ x) ∈ ribbonMoves c u := by
  apply marked_move D hi
  exact motion_complete hm (centralCuts hi) γ x (cut_zero C T m i) (by
    have hh := arity hm hi
    rw [cut_last,hit_length m hi]
    omega)

end Slots

end LeanK6.Divisibility.RootForms
end
