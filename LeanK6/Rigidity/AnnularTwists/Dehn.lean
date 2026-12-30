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

public import LeanK6.Rigidity.AnnularTwists.Spin

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 130000
set_option synthInstance.maxSize 7800
set_option maxRecDepth 5600

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
open Filter Topology Metric Set
open ColoredDisk ColoredDisk.FramedLifts Endpoint
open scoped Classical unitInterval OnePoint

def Collar.Dehn (A : Collar) (F : Ambient) : Prop :=
  A.Supported F ∧ ∃ χ : ℝ → ℝ, ContinuousOn χ (Icc 1 2) ∧
    (χ 1 = 2 * Real.pi ∨ χ 1 = -(2 * Real.pi)) ∧ χ 2 = 0 ∧
    ∀ z ∈ band, F (A.point z) = A.point ((Circle.exp (χ ‖z‖) : ℂ) * z)

namespace Spin

theorem profile : ∃ χ : ℝ → ℝ, ContinuousOn χ (Icc 1 2) ∧
    (χ 1 = 2 * Real.pi ∨ χ 1 = -(2 * Real.pi)) ∧ χ 2 = 0 ∧
    ∀ z : ℂ, atTime 1 z = (Circle.exp (χ ‖z‖) : ℂ) * z := by
  let χ (u : ℝ) := 2 * Real.pi * Real.smoothTransition ((4-u^2)/3)
  refine ⟨χ,Continuous.continuousOn ?_,.inl ?_,?_,?_⟩
  · exact continuous_const.mul (Real.smoothTransition.continuous.comp
      ((continuous_const.sub (continuous_id.pow 2)).div_const _))
  · unfold χ
    rw [Real.smoothTransition.one_of_one_le (by norm_num),mul_one]
  · unfold χ
    rw [Real.smoothTransition.zero_of_nonpos (by norm_num),mul_zero]
  intro z
  rw [atTime,mul_one]
  rfl

end Spin

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
end
