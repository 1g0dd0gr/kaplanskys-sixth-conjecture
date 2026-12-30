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

public import LeanK6.Moduli.Relabeling.Rotation
public import LeanK6.Moduli.MarkedSpheres.Retain

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 220000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.LabelAction
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open LeanK6.Divisibility Algebraic RootComparison.Etale RootComparison.Etale.Clutching
open scoped Classical

open Moduli SiteCover
open LeanK6.PeriodMaps.Spheres
variable {m r : ℕ}

open Ratios.Data (coordinates)

theorem projective_unit (z : ℂˣ) (a b : ℂ) :
    quot ((z : ℂ) * a) ((z : ℂ) * b) = quot a b := by
  by_cases h : b = 0
  · simp [h,quot]
  rw [quot_of_ne (mul_ne_zero z.ne_zero h),quot_of_ne h,mul_div_mul_left _ _ z.ne_zero]

variable {T : Moduli.Tree m} (σ : Equiv.Perm (Fin m))

theorem coarse_curve (q : Coarse T ℂ) :
    (coarse σ q).curve = Curves.permute σ q.curve := by
  apply Curves.injective
  rw [Curves.permute_coords]
  funext i k j
  rw [Coarse.fraction_complex,Coarse.fraction_complex]
  obtain ⟨z,a,b⟩ := (coordinates_coarse σ q).scale i k j
  change quot ((coordinates (coarse σ q)).num i k j) ((coordinates (coarse σ q)).den i k j) =
    quot ((data σ (coordinates q)).num i k j) ((data σ (coordinates q)).den i k j)
  rw [a,b,projective_unit]

variable [Fact (2 ≤ m)]

theorem reframe_curve (x : Frame T r ℂ) :
    (reframe σ x).curve.base = Curves.permute σ x.curve.base :=
  coarse_curve σ x.base

theorem move_curve (x : Framed m r complexPoint) :
    (move σ x).value.curve.base = Curves.permute σ x.value.curve.base :=
  reframe_curve σ x.value

end LeanK6.Divisibility.RootAlgebra.LabelAction
end

