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

public import LeanK6.Rigidity.Pentagon.Integrate
public import LeanK6.Rigidity.Pentagon.Graded

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 310000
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

local notation "h₃" => (Nat.le_succ 2)
local notation "h₄" => (Nat.le_add_right 2 2)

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

local notation "Ω₃" => stack (m := 3) r h₃
local notation "Ω₄" => stack (m := 4) r h₄
local notation "K" => chambers r
local notation "q₅" => quotientMap C T 4 i
local notation "q₄" => fun b => quotientMap C T 3 (M₃ b)

variable {D hi} (b : Fin 5) (A : Block D (m := 3) (Nat.le_succ 2) (merge_hits C T i hi b))
    (B : Block D (m := 4) (Nat.le_add_right 2 2) hi)
    [Fintype ι] [IsSemisimpleRing J]
    (hs : Function.Involutive (HopfAlgebra.antipode ℂ (A := J)))
    (hC : ∀ t, (C t).act T.curl = 1)

open RootSpace
local instance factThree : Fact (2 ≤ 3) := ⟨by decide⟩
local instance factFour : Fact (2 ≤ 4) := ⟨by decide⟩
local notation "β₃" => Coinvariants.contents C T 3 (M₃ b)
local notation "β₄" => Coinvariants.contents C T 4 i
local notation "e₃" => (rfl : β₃ = β₃)
local notation "e₄" => (rfl : β₄ = β₄)

def pairing {E : Type} [AddCommGroup E] [Module ℂ E] (z : E) : Dual ℂ E →ₗ[ℂ] ℂ where
  toFun ξ := ξ z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

include sem in
theorem integrated (d : Graft.Arrangement (cut C T 4 i) 4 r)
    {d₀ : Complements C T 4 i r} (γ : d₀ ⟶ d.parameters)
    (x y : Labelled 3 r) (z : degreeBlock C T 4 i) :
    (Ω₃).form A.ρ A.a x y (imageOf C T 3 (M₃ b) (multiply C T hs hC i b z)) =
      (Ω₄).form B.ρ B.a ((side r b).lift x) ((side r b).lift y) (imageOf C T 4 i z) := by
  have := fiber_finite (C := C) (T := T) (p := p) 3 (H b)
  have := fiber_finite (C := C) (T := T) (p := p) 4 hi
  refine (Tangent.regular Ω₃ A.ρ A.split A.a).integrate_pull (t := Ω₄) B.ρ B.split B.a
    (side r b).chart (side r b).hol
    (pairing (imageOf C T 3 (M₃ b) (multiply C T hs hC i b z)))
    (pairing (imageOf C T 4 i z)) ?_ x y
  intro q v
  have e := graded_on_side sem b A B hs hC d γ (Room.home q) v z
  exact (chamber_read A (Room.home q) v (multiply C T hs hC i b z)).symm.trans
    (e.trans (side_read B (side r b) (Room.home q) v z))

include sem A B hs hC in
theorem integrated_leaves (d : Graft.Arrangement (cut C T 4 i) 4 r)
    {d₀ : Complements C T 4 i r} (γ : d₀ ⟶ d.parameters) (x y : Labelled 3 r) (w : W) :
    restrictedForm D (spheres r) h₃ (anchorOf 3 (H b)) (H b) x y (RibbonOperators.glue C T i b w) =
      restrictedForm D (spheres r) h₄ (anchorOf 4 hi) hi ((side r b).lift x) ((side r b).lift y)
        w := by
  rw [A.pull_cover sem,B.pull_cover sem]
  exact from_quotient C T hs hC i b
    ((Ω₃).form A.ρ A.a x y)
    ((Ω₄).form B.ρ B.a ((side r b).lift x) ((side r b).lift y)) w
    (integrated sem b A B hs hC d γ x y)

end LeanK6.Divisibility.RootForms.Refinement
end
