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

public import LeanK6.Rigidity.TangentDirections.VectorTrack

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 8400
set_option maxRecDepth 4700

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open ColoredDisk ColoredDisk.FramedLifts Endpoint Set
open scoped OnePoint Classical unitInterval ContDiff

namespace FramedMotion
open Topology Filter

namespace Smooth

open Tangent Differential

def Pushes (x y v w : ℂ) (f : Ambient) : Prop :=
  ∃ u : ℂ → ℂ, Coordinates x y f u ∧ ∃ L : Matrix, HasFDerivAt u L 0 ∧ L v = w

def jacobian (L : Matrix) : ℝ :=
  (L 1).re * (L Complex.I).im - (L 1).im * (L Complex.I).re

theorem jacobian_continuous : Continuous jacobian := by unfold jacobian; fun_prop

theorem jacobian_id : jacobian (ContinuousLinearMap.id ℝ ℂ) = 1 := by
  simp [jacobian]

theorem apply_columns (L : Matrix) (z : ℂ) :
    L z = z.re • L 1 + z.im • L Complex.I := by
  rw [← map_smul,← map_smul,← map_add,Complex.real_smul,Complex.real_smul,
    mul_one,Complex.re_add_im]

theorem jacobian_comp (L M : Matrix) : jacobian (L.comp M) = jacobian L * jacobian M := by
  simp only [jacobian,ContinuousLinearMap.comp_apply]
  rw [apply_columns L (M 1),apply_columns L (M Complex.I)]
  simp only [Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul]
  ring

theorem jacobian_scalar {L : Matrix} {a : ℂ} (h : a ≠ 0) (e : ∀ z, L z = z * a) :
    0 < jacobian L := by
  have k := Complex.normSq_pos.mpr h
  rw [jacobian,e,e,one_mul,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im]
  rw [Complex.normSq_apply] at k
  linarith

structure Jet (f : Ambient) (p : TwoSphere) (u : ℂ → ℂ) (L : Matrix) : Prop where
  deriv : HasFDerivAt u L 0
  rule : ∀ᶠ z : ℂ in 𝓝 0, f (coordinate p z) = coordinate (f p) (u z)

namespace Jet

variable {f : Ambient} {p : TwoSphere} {u v : ℂ → ℂ} {L M : Matrix}

theorem zero (h : Jet f p u L) : u 0 = 0 := by
  have e := h.rule.self_of_nhds
  rw [coordinate_zero] at e
  exact OnePoint.coe_injective ((coordinate (f p)).injective
    (e.symm.trans (coordinate_zero _).symm))

theorem unique (h : Jet f p u L) (k : Jet f p v M) : L = M := by
  apply h.deriv.unique (k.deriv.congr_of_eventuallyEq ?_)
  filter_upwards [h.rule,k.rule] with z a b
  exact OnePoint.coe_injective ((coordinate (f p)).injective (a.symm.trans b))

theorem exists_at (hf : Global f) (p : TwoSphere) : ∃ u L, Jet f p u L := by
  obtain ⟨u,c,k⟩ := hf p
  exact ⟨u,_,(c.differentiableAt (by simp)).hasFDerivAt,k⟩

theorem nonzero (h : Jet f p u L) (hf : Diffeo f) : jacobian L ≠ 0 := by
  obtain ⟨v,M,k⟩ := exists_at hf.backward (f p)
  have e : v ∘ u =ᶠ[𝓝 0] id := by
    have ht : Tendsto u (𝓝 0) (𝓝 0) := by
      simpa only [h.zero] using! h.deriv.continuousAt.tendsto
    filter_upwards [h.rule,ht.eventually k.rule] with z hu hv
    change f.symm _ = coordinate (f.symm (f p)) _ at hv
    rw [← hu,f.symm_apply_apply,f.symm_apply_apply] at hv
    exact OnePoint.coe_injective ((coordinate p).injective hv.symm)
  have d : HasFDerivAt (v ∘ u) (M.comp L) 0 :=
    (show HasFDerivAt v M (u 0) from h.zero.symm ▸ k.deriv).comp 0 h.deriv
  have m := congrArg jacobian (d.unique ((hasFDerivAt_id _).congr_of_eventuallyEq e))
  rw [jacobian_comp,jacobian_id] at m
  exact right_ne_zero_of_mul_eq_one m

end Jet

def PositiveAt (f : Ambient) (p : TwoSphere) :=
  ∃ (u : ℂ → ℂ) (L : Matrix), Jet f p u L ∧ 0 < jacobian L

def Positive (f : Ambient) := ∀ p, PositiveAt f p

theorem Jet.positive_iff {f : Ambient} {p : TwoSphere} {u : ℂ → ℂ} {L : Matrix}
    (h : Jet f p u L) : PositiveAt f p ↔ 0 < jacobian L := by
  refine ⟨?_,fun e => ⟨u,L,h,e⟩⟩
  rintro ⟨_,_,k,e⟩
  rwa [h.unique k]

end Smooth
end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
