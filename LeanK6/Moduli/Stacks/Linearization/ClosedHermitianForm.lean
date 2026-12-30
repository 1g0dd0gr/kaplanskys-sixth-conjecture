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

public import LeanK6.Moduli.Stacks.Linearization.Basic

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

def covariant (a : E → E →L[ℂ] E) (z : E) : E →L[ℂ] E := (a z).inverse

def holPart (B : E →L[ℝ] E →L[ℂ] E) (v : E) : E →L[ℂ] E :=
  (2 : ℂ)⁻¹ • (B v - Complex.I • B (Complex.I • v))

structure ClosedHermitianForm (a : E → E →L[ℂ] E) : Prop where
  smooth : ∃ U ∈ 𝓝 (0 : E), ContDiffOn ℝ ∞ a U
  symm : ∀ᶠ x in 𝓝 (0 : E), ∀ v w, Inner.inner ℂ (a x v) w = Inner.inner ℂ v (a x w)
  posdef : ∀ᶠ x in 𝓝 (0 : E), ∀ v, v ≠ 0 → 0 < (Inner.inner ℂ (a x v) v).re
  closed : ∀ v w, holPart (fderiv ℝ (covariant a) 0) v w = holPart (fderiv ℝ (covariant a) 0) w v

structure Chart (a : E → E →L[ℂ] E) where
  forward : E → E
  backward : E → E
  metric : E → E →L[ℂ] E
  normal : Normal metric
  forward_zero : forward 0 = 0
  backward_zero : backward 0 = 0
  forward_hol : ContDiffAt ℂ ∞ forward 0
  backward_hol : ContDiffAt ℂ ∞ backward 0
  forward_near : ∀ᶠ z in 𝓝 (0 : E), ContDiffAt ℂ ∞ forward z
  backward_near : ∀ᶠ z in 𝓝 (0 : E), ContDiffAt ℂ ∞ backward z
  left : ∀ᶠ z in 𝓝 (0 : E), backward (forward z) = z
  right : ∀ᶠ z in 𝓝 (0 : E), forward (backward z) = z
  push : ∀ᶠ z in 𝓝 (0 : E), metric (forward z) = transform (fderiv ℂ forward z) (a z)
  pull : ∀ᶠ z in 𝓝 (0 : E), a (backward z) = transform (fderiv ℂ backward z) (metric z)

end LeanK6.Divisibility.Linearization
end

