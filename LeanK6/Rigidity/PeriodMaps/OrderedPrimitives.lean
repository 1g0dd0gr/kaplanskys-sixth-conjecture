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

public import LeanK6.Rigidity.PeriodMaps.PositiveInterval
public import LeanK6.Rigidity.PeriodMaps.TrackRows
public import LeanK6.Rigidity.PeriodMaps.CentralComparisons
public import LeanK6.Rigidity.PeriodMaps.RawVertex
public import LeanK6.Rigidity.PeriodMaps.LiftedBoundary

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1550000
set_option synthInstance.maxSize 6800
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5300

/-!
The data on uncut words determine the simultaneous descent to the disk quotient,
positive normalization and homogeneity.
-/
noncomputable section
namespace LeanK6.PeriodMaps
open Module
open LeanK6.TraceBounds.AntipodeTrace LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators
open Canonical Selection FourFaces

variable {k : Type} [Field k] [CharZero k] {J : Type*} [Ring J] [HopfAlgebra k J]
  {ι : Type} [DecidableEq ι] [Fintype ι] (C : ι → Label k J) (T : Crossing k J)
  (w : List ι) (μ : Integral k J) {G : Type*} [Group G]
local notation "α" => tally w
local notation "X" => invSpace (Label.act (wordOf C w))

local notation "D₀" => Family.descended C T 3 μ
local notation "τ" => diskAct C T

structure OrderedPrimitives (r n : ℕ) (S : Subgroup G) (u : Period k G (Dual k X))
    (law : Family.BraidRelations C T w u)
    (hs : Function.Involutive (HopfAlgebra.antipode k (A:=J)))
    (hC : ∀ i, (C i).act T.curl = 1) where
  vertices : Type
  group : vertices → Type
  [groups : ∀ i, Group (group i)]
  tree : LiftedBoundary group k (Dual k X) r
  central : Family.TrackRows law 3 (Four.Framed r) unitInterval
  fiveGroup : Type
  [g₅ : Group fiveGroup]
  five : Family.TrackRows law 4 fiveGroup Pentagon.Point
  compare : Family.CentralComparisons central five
  four : ∀ i, tree.n i = 4 → Family.RawVertex C T α central.rows.primitive (tree.p i) (compare.motion hs hC)
  root : vertices
  arity : tree.n root = n
  ordered : group root ≃* S
  identify : (u.pull S.subtype).pull ordered.toMonoidHom = tree.p root

attribute [instance] OrderedPrimitives.groups OrderedPrimitives.g₅

variable [Module.Finite k J] {r n : ℕ} [NeZero r] {S : Subgroup G}
  {u : Period k G (Dual k (invSpace (Label.act (wordOf C w))))} {law : Family.BraidRelations C T w u}
  (hs : Function.Involutive (HopfAlgebra.antipode k (A:=J)))
  {hC : ∀ i, (C i).act T.curl = 1} (ht : diskAct C T T.curl = 1)

include hs ht in
theorem OrderedPrimitives.intervals (p : OrderedPrimitives C T w r n S u law hs hC) :
    ∃ x : OrderedIntervals τ T μ r n S u, homogeneousIntervals C T α x := by
  refine ⟨{
    vertices := p.vertices
    group := p.group
    tree := p.tree.ordered
    charts := unitInterval
    D := normalized C T α μ (D₀ p.central.rows.primitive)
    positive := Unpack.positives C T
    localData := normalized_germs C T α μ (D₀ p.central.rows.primitive) u hs ht
      (Family.Incidence.degree C T α μ u r (D₀ p.central.rows.primitive) (Family.descended C T 4 μ p.five.rows.primitive)
        (Family.RawIncidence.incidence C T α μ u p.central.rows.primitive p.five.rows.primitive hs ht (p.compare.incidence hs hC)))
    four := fun i hi => by
      let a := Family.RawVertex.slice C T α μ p.central.rows.primitive (p.tree.p i) (p.compare.motion hs hC) ht (p.four i hi)
      exact normalized_slice C T α μ (D₀ p.central.rows.primitive) a.choose a.choose_spec
    root := p.root
    arity := p.arity
    ordered := p.ordered
    identify := p.identify }, ?_⟩
  exact normalized_homogeneous C T α μ (D₀ p.central.rows.primitive)

end LeanK6.PeriodMaps
