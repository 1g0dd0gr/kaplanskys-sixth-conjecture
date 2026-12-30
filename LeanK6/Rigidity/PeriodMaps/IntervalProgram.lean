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

public import LeanK6.Rigidity.PeriodMaps.IntervalSlice
public import LeanK6.Rigidity.PeriodMaps.Projected

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 6600
set_option synthInstance.maxHeartbeats 170000

/-! Assemble the geometric conditions on ordered restrictions, locally
exact forms, and their identifications in the four- and five-point
chambers.  No choice of the invariant ring enters those conditions. -/
noncomputable section
namespace LeanK6.PeriodMaps.Canonical
open Module LinearMap
open LeanK6.TraceBounds.AntipodeTrace LeanK6.ColoredSpheres LeanK6.ColoredSpheres.Braid
open LeanK6.ColoredSpheres.Braid.RibbonOperators LeanK6.ColoredSpheres.Bar LeanK6.GroundField
open Atlas Pentagon Unpack
open scoped LeanK6.ColoredSpheres.Bar unitInterval

variable {k B : Type} [Field k] [Ring B] [Algebra k B]
  {J : Type*} [Ring J] [HopfAlgebra k J]
  {X : Type} [AddCommGroup X] [Module k X] {G : Type*} [Group G]

structure OrderedIntervals (τ : J →ₐ[k] Module.End k B) (T : Crossing k J)
    (μ : Integral k J) (r n : ℕ) (S : Subgroup G) (u : Period k G (Dual k X)) where
  vertices : Type
  group : vertices → Type
  [groups : ∀ i, Group (group i)]
  tree : OrderedBoundary group k (Dual k X) r
  charts : Type
  D : Form I (Dual k (Payload k B 3)) charts
  positive : Set B
  localData : Germs τ D μ positive
  four : ∀ i, tree.n i = 4 → IntervalSlice τ T D r (tree.p i)
  root : vertices
  arity : tree.n root = n
  ordered : group root ≃* S
  identify : (u.pull S.subtype).pull ordered.toMonoidHom = tree.p root

attribute [instance] OrderedIntervals.groups

variable {τ : J →ₐ[k] Module.End k B} {T : Crossing k J}
  {μ : Integral k J} {r n : ℕ} {S : Subgroup G} {u : Period k G (Dual k X)}
  (x : OrderedIntervals τ T μ r n S u)

theorem OrderedIntervals.chamber [CharZero k] [Module.Finite k J] [NeZero r]
    {s : ℕ} {d : Fin s → ℕ} [∀ i, NeZero (d i)] («σ» : J ≃ₐ[k] SplitAlg k d)
    (hs : Function.Involutive (HopfAlgebra.antipode k (A:=J)))
    (hm : MultActionCompat τ) (ht : τ T.curl = 1)
    (R : Type) [CommRing R] [Algebra k R] [Algebra R B] [IsScalarTower k R B]
    (hR : ∀ a : R, algebraMap R B a ∈ invSpace τ) :
    ∃ c : OrderedChamber r n S u (b₃ k B) (b₄ k B) (centralTensors k B R),
      c.ch.ξ = Form.read x.D standard := by
  refine ⟨{
    «I» := x.vertices
    J := x.group
    tree := x.tree
    ch := intervalChamber τ μ hs hm R hR x.positive x.D x.localData
    four := fun i hi => Classical.choice
      (interval_slice τ T μ «σ» hs hm ht x.D r (x.tree.p i) (x.four i hi)
        R hR x.positive x.localData)
    root := x.root
    arity := x.arity
    ordered := x.ordered
    identify := x.identify }, rfl⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι] (C : ι → Label k J) (A : Crossing k J)
  (α : ι → ℕ)
local notation "𝓑" => DiskAlg C A

def homogeneousIntervals (y : OrderedIntervals (diskAct C A) A μ r n S u) : Prop :=
  ∀ t : ι → k, ∀ z : Payload k 𝓑 3, Form.Compare y.D y.D
    (probe (applyAll (scale C A t) 3 z)) (probe (RibbonOperators.weight t α • z)) standard standard

theorem homogeneous_read [CharZero k] (y : OrderedIntervals (diskAct C A) A μ r n S u)
    (h : homogeneousIntervals C A α y) :
    Weight C A α (Form.read y.D standard) := by
  intro t z
  have eq : Form.read y.D standard (applyAll (scale C A t) 3 z) =
      Form.read y.D standard (RibbonOperators.weight t α • z) := (h t z).eq _ _ _ _ _ _
  exact eq.trans (map_smul _ _ _)

end LeanK6.PeriodMaps.Canonical
end
