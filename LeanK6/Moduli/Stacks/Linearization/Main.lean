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

public import LeanK6.Moduli.Stacks.Linearization.Average
public import LeanK6.Moduli.Stacks.Linearization.Metric

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LeanK6.Divisibility.Linearization
open Filter Topology Metric
open scoped Classical ContDiff
attribute [local instance] InnerProductSpace.complexToReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {G : Type} [Group G]

local instance : CompleteSpace E := FiniteDimensional.completeSpace ℂ E

namespace Germ

variable (s : Germ G E) {a : E → E →L[ℂ] E}

def linearize [Finite G] (h : Normal a) (k : s.Preserves a) : Frame s a :=
  let _ := Fintype.ofFinite G
  let c := Coordinates.ofDeriv s.average s.average_zero s.average_hol
    (ContinuousLinearEquiv.refl ℂ E) s.average_first
  { forward := c.f
    backward := c.g
    ρ := s.representation h k
    metric := c.push a
    normal := c.push_normal h s.average_first (s.average_second h k)
    forward_zero := c.f_zero
    backward_zero := c.g_zero
    forward_hol := c.f_near.self_of_nhds
    backward_hol := c.g_near.self_of_nhds
    forward_near := c.f_near
    backward_near := c.g_near
    left := c.left
    right := c.right
    action := s.average_action
    conjugate := by
      intro g
      filter_upwards [c.g_tendsto.eventually (s.average_action g),c.right,
        c.g_tendsto.eventually ((s.tends g).eventually c.left)] with z he hr hl
      change c.f (s.φ g (c.g z)) = s.d g (c.f (c.g z)) at he
      rw [hr] at he
      rw [he] at hl
      exact hl.symm
    push := c.push_forward a
    pull := c.pull a }

end Germ

end LeanK6.Divisibility.Linearization
end

