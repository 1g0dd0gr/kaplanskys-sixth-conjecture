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
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {G : Type} [Group G]

namespace Germ

variable (s : Germ G E) {a : E → E →L[ℂ] E}

def d (g : G) : E →L[ℂ] E := fderiv ℂ (s.φ g) 0

theorem derivative (g : G) : HasFDerivAt (s.φ g) (s.d g) 0 :=
  ((s.hol g).differentiableAt (by simp)).hasFDerivAt

theorem tends (g : G) : Tendsto (s.φ g) (𝓝 0) (𝓝 0) :=
  by simpa only [s.fixed] using (s.hol g).continuousAt.tendsto

theorem d_one : s.d 1 = 1 := by
  have h : s.φ 1 =ᶠ[𝓝 0] id := s.unit
  exact (h.fderiv_eq (𝕜 := ℂ)).trans fderiv_id

theorem d_mul (g h : G) : s.d (g * h) = s.d g * s.d h := by
  have e : s.φ (g * h) =ᶠ[𝓝 0] s.φ g ∘ s.φ h := s.mul g h
  have u : HasFDerivAt (s.φ g) (s.d g) (s.φ h 0) := by rw [s.fixed]; exact s.derivative _
  exact (e.fderiv_eq (𝕜 := ℂ)).trans (u.comp 0 (s.derivative h)).fderiv

theorem d_inv_mul (g : G) : s.d g⁻¹ * s.d g = 1 := by
  rw [← s.d_mul,inv_mul_cancel,s.d_one]

theorem d_mul_inv (g : G) : s.d g * s.d g⁻¹ = 1 := by
  rw [← s.d_mul,mul_inv_cancel,s.d_one]

variable [FiniteDimensional ℂ E]
local instance : CompleteSpace E := FiniteDimensional.completeSpace ℂ E

variable (h : Normal a) (k : s.Preserves a)

include h k in
theorem unitary (g : G) : s.d g * star (s.d g) = 1 := by
  have v := (k g).self_of_nhds
  rw [s.fixed,h.one] at v
  exact v.symm

include h k in
theorem star_d (g : G) : star (s.d g) = s.d g⁻¹ := by
  calc
    _ = (s.d g⁻¹ * s.d g) * star (s.d g) := by rw [s.d_inv_mul,one_mul]
    _ = s.d g⁻¹ := by rw [mul_assoc,s.unitary h k,mul_one]

include h k in
theorem d_norm (g : G) (x : E) : ‖s.d g x‖ = ‖x‖ := by
  have u : (ContinuousLinearMap.adjoint (s.d g)).comp (s.d g) = 1 := by
    change star (s.d g) * s.d g = 1
    rw [s.star_d h k,s.d_inv_mul]
  rw [ContinuousLinearMap.apply_norm_eq_sqrt_inner_adjoint_left,u]
  exact (norm_eq_sqrt_re_inner (𝕜:=ℂ) x).symm

def rotation (g : G) : E ≃ₗᵢ[ℂ] E where
  toLinearMap := (s.d g).toLinearMap
  invFun := s.d g⁻¹
  left_inv u := DFunLike.congr_fun (s.d_inv_mul g) u
  right_inv u := DFunLike.congr_fun (s.d_mul_inv g) u
  norm_map' := s.d_norm h k g

def representation : G →* (E ≃ₗᵢ[ℂ] E) where
  toFun := s.rotation h k
  map_one' := LinearIsometryEquiv.ext fun u => DFunLike.congr_fun s.d_one u
  map_mul' g l := LinearIsometryEquiv.ext fun u => DFunLike.congr_fun (s.d_mul g l) u

end Germ

end LeanK6.Divisibility.Linearization
end

