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

public import LeanK6.Rigidity.SphereActions.Exact
public import LeanK6.Rigidity.HarmonicForms.Integral
public import LeanK6.ColoredSpheres.Cabling.Weights

@[expose] public section

set_option autoImplicit false

/-! §4.1. The integrals of the weight forms on the spaces of twisted
stable spheres. -/
noncomputable section
namespace LeanK6.PeriodMaps.Spheres
open Harmonic

/-- The weights of the representations of the groups of twisted spheres. -/
def weights (r : ℕ) [NeZero r] : Weights (spheres r) where
  E hm _ _ _ _ ρ x y := (kahler_exact (r := r) hm).integral ρ x y
  add hm _ _ _ _ ρ x y z := (kahler_exact (r := r) hm).integral_add ρ x y z
  act hm _ _ _ _ ρ g x y := (kahler_exact (r := r) hm).integral_act ρ g x y
  natural hm _ _ _ _ _ _ _ _ ρ σ T hT x y v := (kahler_exact (r := r) hm).integral_natural T hT x y v
  zero hm _ _ _ _ ρ hρ x y := (kahler_exact (r := r) hm).integral_zero hρ x y
  two hm _ _ _ _ _ _ _ _ _ _ _ _ ρ₁ ρ ρ₂ i q hi hq mid mi mq h₁ h₂ :=
    (kahler_exact (r := r) hm).integral_two i q hi hq mid mi mq h₁ h₂
  pull hm hn f hf _ _ _ _ ρ x y :=
    (kahler_exact (r := r) hm).integral_pull (kahler_exact (r := r) hn) hf f.equiv ρ x y

end LeanK6.PeriodMaps.Spheres
end
