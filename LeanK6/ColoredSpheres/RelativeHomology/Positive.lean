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

public import LeanK6.ColoredSpheres.RelativeHomology.Concentrated

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-!
Every nonzero-degree disk component is represented by nonempty ordered words. The unit
spans degree zero.
-/
noncomputable section
open Module TensorProduct LinearMap HopfAlgebra Coalgebra
namespace LeanK6.PeriodMaps.Unpack
open LeanK6.ColoredSpheres.Bar LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators FourFaces
open scoped LeanK6.ColoredSpheres.Bar
set_option maxHeartbeats 350000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000
universe u v w
variable {k : Type u} {J : Type v} [Field k] [Ring J] [HopfAlgebra k J]
variable {I : Type w} [DecidableEq I] [Fintype I] (C : I → Label k J)
  (T : LeanK6.ColoredSpheres.Braid.Crossing k J) (α : I → ℕ)
local notation "U" => fun t => Label.X (wordOf C t)
local notation "B" => DiskAlg C T
local notation "π₀" => single C T

def positives : Set B := {z | ∃ (p : List I) (_ : p ≠ []) (x : U p), z = π₀ p x}

theorem positives_full : Submodule.span k (insert (1:B) (positives C T)) = ⊤ := by
  let W := Submodule.span k (insert (1:B) (positives C T))
  have unit : (1:B) ∈ W := Submodule.subset_span (Set.mem_insert _ _)
  apply eq_top_iff.mpr
  intro z hz
  clear hz
  change z ∈ W
  induction z using disk_ind C T with
  | zero => exact W.zero_mem
  | add x y hx hy => exact W.add_mem hx hy
  | of p x =>
    by_cases hp : p = []
    · subst p
      change k at x
      rw [single_empty,Algebra.algebraMap_eq_smul_one]
      exact W.smul_mem x unit
    · exact Submodule.subset_span (Set.mem_insert_of_mem _ ⟨p,hp,x,rfl⟩)

end LeanK6.PeriodMaps.Unpack

