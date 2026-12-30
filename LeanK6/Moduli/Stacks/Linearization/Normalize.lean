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

public import LeanK6.Moduli.Stacks.Linearization.Quadratic
public import LeanK6.Moduli.Stacks.Linearization.Positive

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

namespace ClosedHermitianForm
variable {a : E → E →L[ℂ] E} (h : ClosedHermitianForm a)
include h

def normalize : Chart a :=
  let L := h.orthonormal.choose
  let c := Coordinates.ofDeriv (h.corrected L) (h.corrected_zero L) (h.corrected_hol L)
    L (h.corrected_first L)
  have u : HasFDerivAt c.f (L : E →L[ℂ] E) 0 := h.corrected_first L
  have b : Normal (c.push a) :=
    { smooth := c.push_smooth h.smooth
      symm := c.push_symm h.symm
      posdef := c.push_posdef h.posdef
      one := by
        rw [Coordinates.push,c.g_zero,u.fderiv]
        exact h.orthonormal.choose_spec
      flat := c.push_flat (h.corrected_flat L) }
  { forward := c.f
    backward := c.g
    metric := c.push a
    normal := b
    forward_zero := c.f_zero
    backward_zero := c.g_zero
    forward_hol := c.f_near.self_of_nhds
    backward_hol := c.g_near.self_of_nhds
    forward_near := c.f_near
    backward_near := c.g_near
    left := c.left
    right := c.right
    push := c.push_forward a
    pull := c.pull a }

end ClosedHermitianForm

end LeanK6.Divisibility.Linearization
end

