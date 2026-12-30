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

public import LeanK6.Rigidity.SphereComparisons.BraidGenerators
public import LeanK6.Rigidity.SphereComparisons.Orientation

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 680000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

/-! # The invariant trace pairing and the trace-zero summand of the dual doubled block -/

noncomputable section

open Module Coalgebra HopfAlgebra
open LeanK6.GroundField LeanK6.TraceBounds.AntipodeTrace LeanK6.PeriodMaps

namespace LeanK6.ColoredSpheres.Braid.RibbonOperators

open DiskBraids

variable {k J : Type*} [Field k] [Ring J] [HopfAlgebra k J]
  {n : ℕ} {d : Fin n → ℕ}
  (e : J ≃ₐ[k] SplitAlg k d) (T : Crossing k J)
  (hs : Function.Involutive (antipode k (A := J))) (H : Integral k J)

local notation "V" => fun p => invSpace (Label.act (word e p))
local notation "W" => fun p => invSpace (Label.act (doubleWord e p))

local notation "D" => fun p => invSpace (Label.act (dualWord e p))

theorem reversedInvariantsToDual_braid {p : List (Fin n)} (g : colored p) (y : D p) :
    reversedInvariantsToDual e T hs H p (rightBraidAction e T hs p g y) =
      Adjoint.dualAction (artinAction e T p) g (reversedInvariantsToDual e T hs H p y) := by
  apply LinearMap.ext
  intro z
  have h := reversedInvariantsToDual_braid_eval e T hs H g y (artinAction e T p g⁻¹ z)
  rw [← mul_apply_eq_comp (artinAction e T p g) (artinAction e T p g⁻¹),
    ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self] at h
  exact h

theorem invariantsToEndomorphisms_conjugation (p : List (Fin n)) (g : colored p) (w : W p) :
    invariantsToEndomorphisms e T hs H p (artinOf (diagonal e) (T.doubled hs) p g w) =
      Adjoint.conjAction (artinAction e T p) g (invariantsToEndomorphisms e T hs H p w) :=
  LinearMap.ext (invariantsToEndomorphisms_adjoint e T hs H g w)

theorem invariantsToEndomorphisms_traceDual (p : List (Fin n)) (g : colored p) (w : W p) :
    Orientation.traceDual (invariantsToEndomorphisms e T hs H p)
        (artinOf (diagonal e) (T.doubled hs) p g w) =
      Adjoint.dualAction (artinOf (diagonal e) (T.doubled hs) p) g
        (Orientation.traceDual (invariantsToEndomorphisms e T hs H p) w) :=
  Orientation.traceDual_equivariant _ _ _ (invariantsToEndomorphisms_conjugation e T hs H p) g w

end LeanK6.ColoredSpheres.Braid.RibbonOperators
