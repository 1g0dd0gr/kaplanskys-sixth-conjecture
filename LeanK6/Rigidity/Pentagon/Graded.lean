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

public import LeanK6.Rigidity.Pentagon.Chamber
public import LeanK6.Rigidity.Pentagon.Blocks

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 205000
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

local notation "h₃" => (Nat.le_succ 2 : 2 ≤ 3)
local notation "h₄" => (Nat.le_add_right 2 2 : 2 ≤ 4)

variable {J : Type*} [Ring J] [HopfAlgebra ℂ J]
  {ι : Type} [DecidableEq ι] {C : ι → Label ℂ J} {T : Crossing ℂ J} {p : List ι}
  {G : Type} [Group G]
  {u : Period ℂ G (Dual ℂ (invSpace (Label.act (wordOf C p))))}
  {law : BraidRelations C T p u} {r : ℕ} [NeZero r] (D : DiskLaw law r)
  (sem : Semisimple (u.T.comp D.disk))
variable {i : (pieces C T 4).index} (hi : hits C T 4 (tally p) i)
local notation "M₃" => RibbonOperators.merge C T i
local notation "H" => merge_hits C T i hi
local notation "W" => invSpace (Action.src (multiAction C T 4) i)

local notation "Ω₃" => stack r h₃
local notation "Ω₄" => stack r h₄
local notation "K" => chambers r
local notation "q₅" => quotientMap C T 4 i
local notation "q₄" => fun b => quotientMap C T 3 (M₃ b)

variable {D hi} (b : Fin 5) (A : Block D (m := 3) (Nat.le_succ 2) (merge_hits C T i hi b))
    (B : Block D (m := 4) (Nat.le_add_right 2 2) hi)
    [Fintype ι] [IsSemisimpleRing J]
    (hs : Function.Involutive (HopfAlgebra.antipode ℂ (A := J)))
    (hC : ∀ t, (C t).act T.curl = 1)

open RootSpace
local instance : Fact (2 ≤ 3) := ⟨by decide⟩
local instance : Fact (2 ≤ 4) := ⟨by decide⟩
local notation "β₃" => Coinvariants.contents C T 3 (M₃ b)
local notation "β₄" => Coinvariants.contents C T 4 i
local notation "e₃" => (rfl : β₃ = β₃)
local notation "e₄" => (rfl : β₄ = β₄)

include sem in
theorem graded_on_side (d : Graft.Arrangement (cut C T 4 i) 4 r)
    {d₀ : Complements C T 4 i r} (γ : d₀ ⟶ d.parameters)
    (x : Room 3 r) (v : Directions 3 r) (z : degreeBlock C T 4 i) :
    chamberRead A x (A.gradedForm e₃ x.base (identify x v)) (multiply C T hs hC i b z) =
      sideRead B (side r b) x
        (RootSpace.pullback (side r b) (B.byDegree e₄) (B.gradedForm e₄) x.base (identify x v)) z := by
  exact (chamber_read A x v (multiply C T hs hC i b z)).trans
    ((on_blocks sem b A B hs hC d γ x.label v z).trans
      (side_read B (side r b) x v z).symm)

end LeanK6.Divisibility.RootForms.Refinement
end
