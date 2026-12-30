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

public import LeanK6.Moduli.Stacks.Properness.Descent
public import LeanK6.Moduli.Stacks.Properness.Separation
public import LeanK6.Moduli.Stacks.Properness.Proper

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LeanK6.Divisibility.Algebraic

variable {R U : Affine} {s t : Regular R U}

theorem finiteDiagonal_iff_valuativeDiagonal : FiniteDiagonal s t ↔ ValuativeDiagonal s t :=
  finiteDiagonal_iff_extension.trans valuativeDiagonal_iff_extension.symm

theorem ProperByValuations.compact (h : ProperByValuations s t) :
    ∃ K : Set U.C, IsCompact K ∧ ∀ x : U.C, ∃ r : R.C, s.map r = x ∧ t.map r ∈ K :=
  h.valuative.compact

theorem FiniteDiagonal.proper (h : FiniteDiagonal s t) :
    IsProperMap (fun r : R.C => (s.map r,t.map r)) :=
  h.valuative.proper

end LeanK6.Divisibility.Algebraic
end
