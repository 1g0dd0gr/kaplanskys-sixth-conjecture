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

public import LeanK6.Moduli.Stacks.Linearization.Jet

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

variable (s : Germ G E) [Fintype G]

def average (z : E) : E := (Fintype.card G : ℂ)⁻¹ • ∑ g : G, s.d g⁻¹ (s.φ g z)

theorem average_zero : s.average 0 = 0 := by simp [average,s.fixed]

theorem average_hol : ∀ᶠ z in 𝓝 (0 : E), ContDiffAt ℂ ∞ s.average z := by
  filter_upwards [eventually_all.mpr s.hol_near] with z hz
  refine ContDiffAt.const_smul _ (ContDiffAt.sum (fun g _ => ?_))
  exact (s.d g⁻¹).contDiff.contDiffAt.comp z (hz g)

theorem average_action (h : G) :
    ∀ᶠ z in 𝓝 (0 : E), s.average (s.φ h z) = s.d h (s.average z) := by
  have e : ∀ᶠ z in 𝓝 (0 : E), ∀ g, s.φ (g*h) z = s.φ g (s.φ h z) :=
    eventually_all.mpr (fun g => s.mul g h)
  filter_upwards [e] with z hz
  rw [average,average,map_smul,map_sum,← Equiv.sum_comp (Equiv.mulRight h)
    (fun g => s.d h (s.d g⁻¹ (s.φ g z)))]
  refine congrArg _ (Finset.sum_congr rfl fun g _ => ?_)
  change s.d g⁻¹ (s.φ g (s.φ h z)) = s.d h (s.d (g*h)⁻¹ (s.φ (g*h) z))
  rw [hz g,mul_inv_rev,s.d_mul]
  have q : s.d h * (s.d h⁻¹ * s.d g⁻¹) = s.d g⁻¹ := by
    rw [← mul_assoc,s.d_mul_inv,one_mul]
  exact (DFunLike.congr_fun q _).symm

def differential (z : E) : E →L[ℂ] E :=
  (Fintype.card G : ℂ)⁻¹ • ∑ g : G, s.d g⁻¹ * fderiv ℂ (s.φ g) z

theorem average_derivative :
    ∀ᶠ z in 𝓝 (0 : E), HasFDerivAt s.average (s.differential z) z := by
  filter_upwards [eventually_all.mpr s.hol_near] with z hz
  refine HasFDerivAt.fun_const_smul (HasFDerivAt.fun_sum (fun g _ => ?_)) _
  exact (s.d g⁻¹).hasFDerivAt.comp z ((hz g).differentiableAt (by simp)).hasFDerivAt

theorem differential_zero : s.differential 0 = 1 := by
  have u (g : G) : s.d g⁻¹ * fderiv ℂ (s.φ g) 0 = 1 := s.d_inv_mul g
  have ne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [differential,Finset.sum_congr rfl (fun g _ => u g),Finset.sum_const,
      Finset.card_univ,← Nat.cast_smul_eq_nsmul ℂ,inv_smul_smul₀ ne]

theorem average_first : HasFDerivAt s.average (1 : E →L[ℂ] E) 0 :=
  s.differential_zero ▸ s.average_derivative.self_of_nhds

variable [FiniteDimensional ℂ E] {a : E → E →L[ℂ] E}

theorem average_second (h : Normal a) (k : s.Preserves a) :
    HasFDerivAt (fderiv ℂ s.average) (0 : E →L[ℂ] E →L[ℂ] E) 0 := by
  have u (g : G) : HasFDerivAt (fun z => s.d g⁻¹ * fderiv ℂ (s.φ g) z)
      (0 : E →L[ℂ] E →L[ℂ] E) 0 := by
    have e := (ContinuousLinearMap.mul ℂ (E →L[ℂ] E)
      (s.d g⁻¹)).hasFDerivAt.comp 0 (s.second h k g)
    rw [ContinuousLinearMap.comp_zero] at e
    exact e
  have t := (HasFDerivAt.fun_sum (u:=Finset.univ) (fun g _ => u g)).fun_const_smul
    ((Fintype.card G : ℂ)⁻¹)
  rw [Finset.sum_const_zero,smul_zero] at t
  exact t.congr_of_eventuallyEq (s.average_derivative.mono (fun _ d => d.fderiv))

end Germ

end LeanK6.Divisibility.Linearization
end

