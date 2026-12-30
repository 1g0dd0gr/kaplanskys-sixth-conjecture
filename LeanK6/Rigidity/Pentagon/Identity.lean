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

public import LeanK6.Rigidity.Pentagon.Comparison

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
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
open Module InvariantIntegral FourFaces Canonical Cochain Pentagon Atlas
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
theorem lemma_4_3 (L : ChamberLift (chambers r)) :
    let ξ' : Dual ℂ (Payload ℂ (DiskAlg C T) 3) := Atlas.Form.read (Selection.normalized C T (tally p) μ D₀) standard
    (∀ a b c d : DiskAlg C T, ξ' (a ⊗ₜ[ℂ] (b ⊗ₜ[ℂ] (c ⊗ₜ[ℂ] d))) =
      -ξ' (d ⊗ₜ[ℂ] (a ⊗ₜ[ℂ] (b ⊗ₜ[ℂ] c)))) ∧
    ξ'.comp (b₄ ℂ (DiskAlg C T)) = 0 ∧
    ∀ a b c d e : DiskAlg C T,
      ξ' ((e*a) ⊗ₜ[ℂ] (b ⊗ₜ[ℂ] (c ⊗ₜ[ℂ] d))) - ξ' (e ⊗ₜ[ℂ] ((a*b) ⊗ₜ[ℂ] (c ⊗ₜ[ℂ] d))) +
        ξ' (e ⊗ₜ[ℂ] (a ⊗ₜ[ℂ] ((b*c) ⊗ₜ[ℂ] d))) - ξ' (e ⊗ₜ[ℂ] (a ⊗ₜ[ℂ] (b ⊗ₜ[ℂ] (c*d)))) +
        ξ' ((d*e) ⊗ₜ[ℂ] (a ⊗ₜ[ℂ] (b ⊗ₜ[ℂ] c))) = 0 := by
  have : IsSemisimpleRing J := LeanK6.TraceBounds.semisimple_of_involutive hs
  obtain ⟨w,hw,_,_⟩ := RootForms.lemma_4_2 D sem (m := 3) (Nat.le_succ 2) μ hs hC
  intro ξ'
  have eq : ξ' = w (L.seg 1) (L.seg 0) := by
    rw [L.seg_eq]
    exact period_reading D sem (chambers r) μ hw (haar_reading D sem (chambers r) μ)
  rw [eq]
  exact BoundaryRigidity.lemma_4_3_of_degree D sem (chambers r) μ hs hC hw L
    (degree_comparisons D sem μ hs hC L)

end LeanK6.Divisibility.RootForms.Refinement
end
