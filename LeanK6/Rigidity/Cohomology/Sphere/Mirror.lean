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

public import LeanK6.ColoredSpheres.RibbonOperators.Split
public import LeanK6.ColoredSpheres.RibbonOperators.Curl

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace LeanK6.ColoredSpheres.Braid.RibbonOperators.Capsule
open LeanK6.GroundField HopfAlgebra
variable {k J : Type*} [Field k] [Ring J] [HopfAlgebra k J]
  {n : ℕ} {d : Fin n → ℕ} (e : J ≃ₐ[k] SplitAlg k d)
  (T : Crossing k J) (hs : Function.Involutive (antipode k (A:=J)))
  [CharZero k] [∀ i, NeZero (d i)]

include e hs in
theorem mirror : antipode k T.twist = T.twist := by
  simp only [Crossing.twist,← T.antipode_reverse_curl hs,(T.reverse hs).antipode_curl e hs]

end LeanK6.ColoredSpheres.Braid.RibbonOperators.Capsule
