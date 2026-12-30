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
public import LeanK6.Moduli.RootStacks.Metrics.Covariant

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 9500
set_option synthInstance.maxHeartbeats 135000

namespace LeanK6.Divisibility.RootMetric
open Filter Topology Metric
open scoped Classical ContDiff
attribute [local instance] InnerProductSpace.complexToReal

open LeanK6.PeriodMaps.Harmonic Linearization

variable {E M : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup M] [InnerProductSpace ℂ M] [FiniteDimensional ℂ M]
local instance : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
local instance : CompleteSpace M := FiniteDimensional.completeSpace ℂ M

theorem cancel_gram (A B : M →L[ℂ] M) (h : B.IsInvertible)
    (e : B = A.comp (ContinuousLinearMap.adjoint A)) (v w : M) :
    Inner.inner ℂ (B.inverse (A v)) (A w) = Inner.inner ℂ v w := by
  have s : Function.Surjective A := by
    intro y
    obtain ⟨x,rfl⟩ := h.surjective y
    exact ⟨ContinuousLinearMap.adjoint A x, DFunLike.congr_fun e.symm x⟩
  have i : Function.Injective A := (LinearMap.injective_iff_surjective (f:=A.toLinearMap)).mpr s
  rw [← ContinuousLinearMap.adjoint_inner_left]
  congr 1
  apply i
  exact (DFunLike.congr_fun e.symm _).trans (h.self_apply_inverse (A v))

variable {Γ X : Type} [Group Γ] [MulAction Γ X] (K : Elliptic.ClosedHermitianForm Γ X)

local instance : CompleteSpace K.E := FiniteDimensional.completeSpace ℂ K.E

def metric (p : X) (f : E → K.E) : E → K.E →L[ℂ] K.E :=
  fun z => (K.a p (f z)).inverse

omit [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] in
theorem metric_center {x : E} {p : X} {f : E → K.E} (e : f x = 0) :
    metric K p f x = 1 := by
  rw [metric,e,K.one]
  exact ContinuousLinearMap.inverse_id

omit [FiniteDimensional ℂ E] in
theorem metric_smooth {x : E} {p : X} {f : E → K.E} (h : ContDiffAt ℂ ∞ f x) (e : f x = 0) :
    ContDiffAt ℝ ∞ (metric K p f) x := by
  have z : f x ∈ ball (0 : K.E) (K.r p) := e ▸ mem_ball_self (K.pos p)
  have v := invertible_of_posdef (K.posdef p _ z)
  have a := (K.smooth p).contDiffAt (isOpen_ball.mem_nhds z)
  exact ((v.contDiffAt_map_inverse (n:=∞)).restrict_scalars ℝ).comp x
    (a.comp x (h.restrict_scalars ℝ))

omit [FiniteDimensional ℂ E] in
theorem metric_flat {x : E} {p : X} {f : E → K.E} (h : ContDiffAt ℂ ∞ f x) (e : f x = 0) :
    HasFDerivAt (metric K p f) (0 : E →L[ℝ] K.E →L[ℂ] K.E) x := by
  have z : f x ∈ ball (0 : K.E) (K.r p) := e ▸ mem_ball_self (K.pos p)
  have v := invertible_of_posdef (K.posdef p _ z)
  have a := ((K.smooth p).contDiffAt (isOpen_ball.mem_nhds z)).differentiableAt (by simp)
  have b := (v.contDiffAt_map_inverse (n:=∞)).restrict_scalars ℝ
  have c := (b.differentiableAt (by simp)).hasFDerivAt.comp x
    (a.hasFDerivAt.comp x ((h.restrict_scalars ℝ).differentiableAt (by simp)).hasFDerivAt)
  apply c.congr_fderiv
  rw [show fderiv ℝ (K.a p) (f x) = 0 by rw [e,K.flat],
    ContinuousLinearMap.zero_comp,ContinuousLinearMap.comp_zero]


end LeanK6.Divisibility.RootMetric
end
