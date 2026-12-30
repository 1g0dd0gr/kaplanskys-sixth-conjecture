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

public import LeanK6.Rigidity.SphereComparisons.Simultaneous

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 240000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

/-! # Orientation duality for the full colored braid groupoid -/

noncomputable section

open Module Coalgebra HopfAlgebra TensorProduct
open LeanK6.GroundField LeanK6.PeriodMaps.InvariantIntegral LeanK6.TraceBounds.AntipodeTrace

namespace LeanK6.ColoredSpheres.Braid.RibbonOperators
open DiskBraids

variable {k J : Type*} [Field k] [Ring J] [HopfAlgebra k J]
  {n : ℕ} {d : Fin n → ℕ}
  (e : J ≃ₐ[k] SplitAlg k d) (T : Crossing k J)
  (hs : Function.Involutive (antipode k (A := J))) (H : Integral k J)

local notation "V" => fun p => invSpace (Label.act (word e p))
local notation "W" => fun p => invSpace (Label.act (doubleWord e p))

local notation "D" => fun p => invSpace (Label.act (dualWord e p))

variable {p q r : List (Fin n)}

abbrev rightBraidAction (p : List (Fin n)) :=
  artinOf (dualLetter e) (T.reverse hs) p

theorem wordProductInvariants_symm_braid (g : colored p) (x : V p) (y : D p) :
    artinOf (diagonal e) (T.doubled hs) p g ((wordProductInvariants H e p).symm
        (x ⊗ₜ[k] y)) =
      (wordProductInvariants H e p).symm
        (artinAction e T p g x ⊗ₜ[k] rightBraidAction e T hs p g y) :=
  (InvariantSectorSquare_tracks e T hs H (p:=p) (q:=p) rfl (liftLoop_track (diagonal e) (T.doubled hs) g)
    (liftLoop_track (letter e) T g) (liftLoop_track (dualLetter e) (T.reverse hs) g)).factors
    x y

theorem reversedInvariantsToDual_braid_eval (g : colored p) (y : D p) (z : V p) :
    reversedInvariantsToDual e T hs H p (rightBraidAction e T hs p g y) (artinAction e T p g z) =
      reversedInvariantsToDual e T hs H p y z :=
  (InvariantSectorSquare_tracks e T hs H (p:=p) (q:=p) rfl (liftLoop_track (diagonal e) (T.doubled hs) g)
    (liftLoop_track (letter e) T g) (liftLoop_track (dualLetter e) (T.reverse hs) g)).pairing
    y z

theorem invariantsToEndomorphisms_braid (g : colored p) (w : W p) (z : V p) :
    invariantsToEndomorphisms e T hs H p (artinOf (diagonal e) (T.doubled hs) p g w)
        (artinAction e T p g z) =
      artinAction e T p g (invariantsToEndomorphisms e T hs H p w z) :=
  (InvariantSectorSquare_tracks e T hs H (p:=p) (q:=p) rfl (liftLoop_track (diagonal e) (T.doubled hs) g)
    (liftLoop_track (letter e) T g) (liftLoop_track (dualLetter e) (T.reverse hs) g)).action
    w z

theorem invariantsToEndomorphisms_adjoint (g : colored p) (w : W p) (z : V p) :
    invariantsToEndomorphisms e T hs H p (artinOf (diagonal e) (T.doubled hs) p g w) z =
      artinAction e T p g (invariantsToEndomorphisms e T hs H p w (artinAction e T p g⁻¹ z)) := by
  have h := invariantsToEndomorphisms_braid e T hs H g w (artinAction e T p g⁻¹ z)
  have he : artinAction e T p g (artinAction e T p g⁻¹ z) = z := by
    rw [← mul_apply_eq_comp (artinAction e T p g) (artinAction e T p g⁻¹),
      ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  rw [he] at h
  exact h

end LeanK6.ColoredSpheres.Braid.RibbonOperators

end
