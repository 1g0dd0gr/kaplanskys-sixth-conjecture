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

public import LeanK6.Divisibility.PartialTraces.Resolution

public section

/-!
# Partial trace with the exact scaling of Proposition 7.1

When the value group is ℝ, the choice of λ is independent of the accuracy ε in the
scalar lift. A zero iterate imposes no upper bound on the scaling.
-/

namespace LeanK6.PartialTrace
open Matrix LeanK6.TracePairing

variable {K X B W : Type*} [Field K] [Fintype B] [DecidableEq B]
  [Fintype X] [DecidableEq X] [Fintype W] [DecidableEq W]
  {p₀ : ℕ} {v : K → ℝ}

/-- The positive stage is m = n + 1. The comparison takes t equal to
the value of the iterate divided by m when finite. If it is infinite,
comparison with every real t forces the trace to vanish. -/
theorem Stages.exact_bound {L : X → Matrix B B K}
    {p : Matrix B W K} {i : Matrix W B K} (hi : p * i = 1)
    (hv : NormalizedAt p₀ v) (hval : ∀ t, ∃ x : K, x ≠ 0 ∧ v x = t)
    {sR : (X → K) → Value} (S : Stages L p i v sR) (n : ℕ) :
    S.sA n (presented L p i) ≤ (n+1) • sR (ptr L) := by
  apply finite_compare
  intro t ht
  obtain ⟨lam,hl,rfl⟩ := hval t
  have hq := companion_equation L p i hi n hl
  have lift := S.lift n lam hl ⟨_, quotient_section L p i hi n lam⟩
  apply le_trans _ (closure_bound _ _ _ _ hq (S.compatible n lam hl) lift)
  rw [companion_split]
  exact shift_estimate hv (S.shiftRule n) hl n ht

/-- Combine the fixed finite list of simple maps, the uniform row
estimate and the exact partial trace inequality. The two coevaluations
are structural maps, so bending preserves integrality. -/
theorem Controlled.exact_bounded {V : Type*} [Fintype V] [DecidableEq V]
    (hv : NormalizedAt p₀ v) (hval : ∀ t, ∃ x : K, x ≠ 0 ∧ v x = t)
    {F : (V × V) → (V × V) → Matrix B B K} (C : Controlled v F) :
    InBoundedMonoid v (bent F) := by
  have hb := bounded_of_resolution C.epi C.sectionMap C.decomposition C.stages.sA C.norms
  have hr := nonnegative_of_bounded _ _ (C.stages.exact_bound C.split hv hval) hb
  rw [← outerBend_eq F]
  exact bounded_on_bend C.bend hr

end LeanK6.PartialTrace
