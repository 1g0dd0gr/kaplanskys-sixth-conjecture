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

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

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

def transform (L A : E →L[ℂ] E) : E →L[ℂ] E :=
  L.comp (A.comp (ContinuousLinearMap.adjoint L))

structure Germ (G E : Type) [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  φ : G → E → E
  fixed : ∀ g, φ g 0 = 0
  hol_near : ∀ g, ∀ᶠ z in 𝓝 (0 : E), ContDiffAt ℂ ∞ (φ g) z
  hol : ∀ g, ContDiffAt ℂ ∞ (φ g) 0 := fun g => (hol_near g).self_of_nhds
  unit : ∀ᶠ z in 𝓝 (0 : E), φ 1 z = z
  mul : ∀ g h, ∀ᶠ z in 𝓝 (0 : E), φ (g * h) z = φ g (φ h z)

structure Normal (a : E → E →L[ℂ] E) : Prop where
  smooth : ∃ U ∈ 𝓝 (0 : E), ContDiffOn ℝ ∞ a U
  symm : ∀ᶠ x in 𝓝 (0 : E), ∀ v w, Inner.inner ℂ (a x v) w = Inner.inner ℂ v (a x w)
  posdef : ∀ᶠ x in 𝓝 (0 : E), ∀ v, v ≠ 0 → 0 < (Inner.inner ℂ (a x v) v).re
  one : a 0 = 1
  flat : fderiv ℝ a 0 = 0

def Germ.Preserves (s : Germ G E) (a : E → E →L[ℂ] E) : Prop :=
  ∀ g, ∀ᶠ z in 𝓝 (0 : E), a (s.φ g z) = transform (fderiv ℂ (s.φ g) z) (a z)

structure Frame (s : Germ G E) (a : E → E →L[ℂ] E) where
  forward : E → E
  backward : E → E
  ρ : G →* (E ≃ₗᵢ[ℂ] E)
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
  action : ∀ g, ∀ᶠ z in 𝓝 (0 : E), forward (s.φ g z) = ρ g (forward z)
  conjugate : ∀ g, ∀ᶠ z in 𝓝 (0 : E), s.φ g (backward z) = backward (ρ g z)
  push : ∀ᶠ z in 𝓝 (0 : E), metric (forward z) = transform (fderiv ℂ forward z) (a z)
  pull : ∀ᶠ z in 𝓝 (0 : E), a (backward z) = transform (fderiv ℂ backward z) (metric z)

end LeanK6.Divisibility.Linearization
end

