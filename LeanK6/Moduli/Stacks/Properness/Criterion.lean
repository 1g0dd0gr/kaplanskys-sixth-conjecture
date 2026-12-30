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

public import LeanK6.Moduli.Stacks.Presentations.Affine
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.FieldTheory.IsAlgClosed.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LeanK6.Divisibility.Algebraic

variable {U R : Affine} (s t : Regular R U)

def Valuative : Prop :=
  ∀ (K : Type) [Field K] [Algebra ℂ K] [IsAlgClosed K] (O : ValuationSubring K),
    (∀ c : ℂ, algebraMap ℂ K c ∈ O) →
    ∀ x : U.Pt K, ∃ r : R.Pt K, s.app r = x ∧ ∀ i, (t.app r).val i ∈ O

def ValuativeDiagonal : Prop :=
  ∀ (K : Type) [Field K] [Algebra ℂ K] [IsAlgClosed K] (O : ValuationSubring K),
    (∀ c : ℂ, algebraMap ℂ K c ∈ O) →
    ∀ r : R.Pt K, (∀ i, (s.app r).val i ∈ O) →
      (∀ i, (t.app r).val i ∈ O) → ∀ i, r.val i ∈ O

end LeanK6.Divisibility.Algebraic
end
