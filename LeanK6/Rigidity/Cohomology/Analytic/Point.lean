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

public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.Basic.Complex.Basic

@[expose] public section

/-!
Complex points of a scheme over ℂ. This is the source of Mathlib's
pointEquivClosedPoint, before passing to the underlying scheme points.
-/

noncomputable section

namespace AnalyticPoints
open AlgebraicGeometry CategoryTheory

variable {Z : Scheme.{0}} (π : Z ⟶ Spec (CommRingCat.of ℂ))

abbrev Point := {u : Spec (CommRingCat.of ℂ) ⟶ Z // u ≫ π = 𝟙 _}

end AnalyticPoints
