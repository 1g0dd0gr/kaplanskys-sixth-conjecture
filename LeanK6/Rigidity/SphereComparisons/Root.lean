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

public import LeanK6.Rigidity.SphereComparisons.Trace
public import LeanK6.Rigidity.SphereComparisons.SeamDoublePower
public import LeanK6.ColoredSpheres.RibbonOperators.Torsion

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 680000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

/-! # Orientation duality on the twist-power quotient of the colored braid group -/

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

variable {r : ℕ} (hr : T.curl ^ r = 1) (p : List (Fin n))

include hr in
theorem double_kernel :
    OrderedPowers.colored (turns p) r ≤ (artinOf (diagonal e) (T.doubled hs) p).ker :=
  seam_double_disk_kernel e T hs hr p

/-- The doubled action on the quotient by the prescribed twist powers. -/
def doubleRoot :
    (colored p ⧸ OrderedPowers.colored (turns p) r) →* Module.End k (W p) :=
  QuotientGroup.lift _ _ (double_kernel e T hs hr p)

theorem doubleRoot_mk (g : colored p) :
    doubleRoot e T hs hr p (QuotientGroup.mk' _ g) =
      artinOf (diagonal e) (T.doubled hs) p g :=
  QuotientGroup.lift_mk _ _ _

theorem invariantsToEndomorphisms_root_conjugation (g : colored p ⧸ OrderedPowers.colored (turns p) r)
    (w : W p) :
    invariantsToEndomorphisms e T hs H p (doubleRoot e T hs hr p g w) =
      Adjoint.conjAction (rootedAction e T hs hr p) g (invariantsToEndomorphisms e T hs H p w) := by
  obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective _ g
  rw [doubleRoot_mk, invariantsToEndomorphisms_conjugation, Adjoint.conj_apply, Adjoint.conj_apply,
    ← map_inv, rootedAction_mk, rootedAction_mk]

include H in
/-- The concrete and endomorphism formulations of the same H¹-vanishing assertion. -/
theorem invariantsToEndomorphisms_root_rigid_iff :
    Rigid (Adjoint.dualAction (doubleRoot e T hs hr p)) ↔
      Rigid (Adjoint.dualAction (Adjoint.conjAction (rootedAction e T hs hr p))) :=
  Orientation.dual_rigid_iff _ _ _ (invariantsToEndomorphisms_root_conjugation e T hs H hr p)

end LeanK6.ColoredSpheres.Braid.RibbonOperators
