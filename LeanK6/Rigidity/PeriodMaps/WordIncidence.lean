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

public import LeanK6.ColoredSpheres.RelativeHomology.BundleTests
public import LeanK6.ColoredSpheres.RelativeHomology.SideSpace
public import LeanK6.Rigidity.PeriodMaps.Complementary

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1550000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 5300

/-! §§4.2–4.4. The tests use only nonempty raw words whose concatenation
has exactly the prescribed color multiplicities. The label test uses a
flat invariant in each of the four disks separately. -/
noncomputable section
namespace LeanK6.PeriodMaps.Family
open Module
open LeanK6.TraceBounds.AntipodeTrace LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators
open Selection Unpack Atlas Pentagon
open LeanK6.ColoredSpheres.Bar
open scoped LeanK6.ColoredSpheres.Bar

variable {k : Type} [Field k] [CharZero k] {J : Type*} [Ring J] [HopfAlgebra k J]
  {ι : Type} [DecidableEq ι] [Fintype ι] (C : ι → Label k J) (T : Crossing k J)
  (α : ι → ℕ) (μ : Integral k J)
  {X : Type} [AddCommGroup X] [Module k X] {G : Type*} [Group G]
  (u : Period k G (Dual k X)) (r : ℕ)
local notation "B" => DiskAlg C T
local notation "χ" => diskAct C T
local notation "A₄" => multiAction C T 3
local notation "A₅" => multiAction C T 4
local notation "π₀" => single C T
local notation "act₀" => fun p => Label.act (wordOf C p)

variable (D : Form unitInterval (Dual k (Payload k (DiskAlg C T) 3)) unitInterval)
  (P₅ : Form Point (Dual k (Payload k (DiskAlg C T) 4)) Point)

def turnspace : Submodule k (Payload k B 3) :=
  matchesOn D D LinearMap.id (spin χ T 2).toLinearMap standard standard.symm

structure Incidence : Prop where
  turn : ∀ i, hits C T 3 α i → ∀ y : invSpace ((A₄).src i),
    (bundles C T).q i y.val ∈ turnspace C T D
  label : ∀ e a b c : List ι, hits C T 3 α (e,a,b,c) →
    ∀ (x₁ : invSpace (act₀ e)) (x₂ : invSpace (act₀ a))
      (x₃ : invSpace (act₀ b)) (x₄ : invSpace (act₀ c)),
      Canonical.labelGerm D u r (word4 (π₀ e x₁.val) (π₀ a x₂.val) (π₀ b x₃.val) (π₀ c x₄.val))
  edge : ∀ i, hits C T 4 α i → ∀ y : invSpace ((A₅).src i),
    (chamber C T).q i y.val ∈ rim D P₅

include μ in
theorem Incidence.degree (h : Incidence C T α u r D P₅) :
    DegreeSlice C T α u D r where
  rotate _ hx := test_four C T α μ (turnspace C T D) h.turn hx
  labelled := by
    intro x hx
    refine test_trivial C T α μ (Submodule.span k {z | Canonical.labelGerm D u r z}) ?_ hx
    intro e a b c hi x₁ x₂ x₃ x₄
    exact Submodule.subset_span (h.label e a b c hi x₁ x₂ x₃ x₄)
  pentagon _ hy := rim_sides D P₅ (test_five C T α μ (rim D P₅) h.edge hy)

end LeanK6.PeriodMaps.Family
