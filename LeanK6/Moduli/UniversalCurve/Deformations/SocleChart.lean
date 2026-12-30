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

public import LeanK6.Moduli.UniversalCurve.Deformations.SocleNode

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 8400
set_option maxRecDepth 4700

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open CategoryTheory Opposite Algebraic.Fibered


namespace Models.Socle

open Windows

variable {R L : Type} [CommRing R] [CommRing L] [IsLocalRing L]
variable {m : ℕ} {T : Tree m} {d : Data m R}

theorem source (hm : 2 ≤ m) (h : d.Fits T) (q : Slot T)
    {φ : (model hm h q).Source →+* L} (l : Fractions φ)
    (locality : ∀ r : R, IsUnit (φ (algebraMap R _ r)) → IsUnit r)
    (w : Supported (φ.comp (algebraMap R _))) : Common R := by
  cases q with
  | input i => exact line l locality w
  | output => exact line l locality w
  | node N => exact node (Data.Moving.Seam.ofTree h N).t l locality w

theorem chart (hm : 2 ≤ m) (h : d.Fits T) (q : Slot T)
    {φ : Coordinate hm h q →+* L} (l : Fractions φ)
    (locality : ∀ r : R, IsUnit (φ (algebraMap R _ r)) → IsUnit r)
    (w : Supported (φ.comp (algebraMap R _))) : Common R := by
  let P := model hm h q
  have loc : Fractions (algebraMap P.Source P.Coordinate) :=
    Fractions.localization (Submonoid.powers P.key)
  exact source hm h q (l.comp loc) locality w

end Models.Socle

end LeanK6.Divisibility.RootAlgebra.Ratios
end
