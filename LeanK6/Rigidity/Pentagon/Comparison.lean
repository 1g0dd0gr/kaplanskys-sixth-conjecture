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

public import LeanK6.Rigidity.Pentagon.Sides

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 260000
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

variable {J : Type*} [Ring J] [HopfAlgebra ℂ J]
  {ι : Type} [DecidableEq ι] {C : ι → Label ℂ J} {T : Crossing ℂ J} {p : List ι}
  {G : Type} [Group G]
  {u : Period ℂ G (Dual ℂ (invSpace (Label.act (wordOf C p))))}
  {law : BraidRelations C T p u} {r : ℕ} [NeZero r] (D : DiskLaw law r)
  (sem : Semisimple (u.T.comp D.disk))

variable [Fintype ι] (μ : Integral ℂ J) [Module.Finite ℂ J]
    (hs : Function.Involutive (HopfAlgebra.antipode ℂ (A := J)))
    (hC : ∀ t, (C t).act T.curl = 1)
local notation "D₀" => interval₀ D sem (chambers r) μ

include hs hC in
theorem degree_comparisons (L : ChamberLift (chambers r)) :
    Selection.DegreeSlice C T (tally p) u D₀ r := by
  have : IsSemisimpleRing J := LeanK6.TraceBounds.semisimple_of_involutive hs
  obtain ⟨w,hw,_,systems⟩ := RootForms.lemma_4_2 D sem (m := 4) (Nat.le_add_right 2 2) μ hs hC
  refine BoundaryRigidity.degree_of_edges D sem (chambers r) μ hs hC L w ?_
  intro i hi b x z hz
  obtain ⟨B,_⟩ := systems i hi
  obtain ⟨A⟩ := exists_block D sem (m := 3) (Nat.le_succ 2) (merge_hits C T i hi b) μ hs hC
  exact edge_by_pull D sem hi μ hs hC hw b A B L x z hz

end LeanK6.Divisibility.RootForms.Refinement
end
