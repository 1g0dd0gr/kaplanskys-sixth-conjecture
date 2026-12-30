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

public import LeanK6.Moduli.Stacks.Linearization.ClosedHermitianForm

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


theorem invertible_of_trivial_kernel (A : E →L[ℂ] E) (v : ∀ x, A x = 0 → x = 0) :
    A.IsInvertible := by
  have i : A.toLinearMap.ker = ⊥ := LinearMap.ker_eq_bot'.mpr v
  have s : A.toLinearMap.range = ⊤ := LinearMap.range_eq_top.mpr
    (LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp i))
  exact ⟨ContinuousLinearEquiv.ofBijective A i s,rfl⟩

namespace ClosedHermitianForm
variable {a : E → E →L[ℂ] E} (h : ClosedHermitianForm a)
include h

theorem invertible : ∀ᶠ z in 𝓝 (0 : E), (a z).IsInvertible := by
  filter_upwards [h.posdef] with z hz
  refine invertible_of_trivial_kernel _ (fun x hx => ?_)
  by_contra ne
  have t := hz x ne
  rw [hx,inner_zero_left] at t
  exact lt_irrefl _ t

theorem self_adjoint : ∀ᶠ z in 𝓝 (0 : E), star (a z) = a z := by
  filter_upwards [h.symm] with z hz
  exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hz).star_eq

theorem mul_covariant : ∀ᶠ z in 𝓝 (0 : E), a z * covariant a z = 1 :=
  h.invertible.mono fun _ t => t.self_comp_inverse

theorem covariant_mul : ∀ᶠ z in 𝓝 (0 : E), covariant a z * a z = 1 :=
  h.invertible.mono fun _ t => t.inverse_comp_self

theorem covariant_self_adjoint : ∀ᶠ z in 𝓝 (0 : E), star (covariant a z) = covariant a z := by
  filter_upwards [h.self_adjoint,h.mul_covariant] with z u v
  have w := congrArg star v
  rw [star_mul,u,star_one] at w
  calc
    _ = star (covariant a z) * (a z * covariant a z) := by rw [v,mul_one]
    _ = covariant a z := by rw [← mul_assoc,w,one_mul]

omit [FiniteDimensional ℂ E] in
theorem deriv : HasFDerivAt a (fderiv ℝ a 0) 0 := by
  obtain ⟨U,u,v⟩ := h.smooth
  exact ((v.contDiffAt u).differentiableAt (by simp)).hasFDerivAt

theorem covariant_deriv : HasFDerivAt (covariant a) (fderiv ℝ (covariant a) 0) 0 := by
  have c := h.invertible.self_of_nhds.contDiffAt_map_inverse (n := ∞)
  exact (((c.restrict_scalars ℝ).differentiableAt (by simp)).comp 0 h.deriv.differentiableAt).hasFDerivAt

end ClosedHermitianForm

end LeanK6.Divisibility.Linearization
end

