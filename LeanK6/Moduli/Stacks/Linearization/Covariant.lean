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

public import LeanK6.Moduli.Stacks.Linearization.Invertible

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

def fundamental (g : E → E →L[ℂ] E) (z v w : E) : ℝ :=
  (Inner.inner ℂ (g z v) w).im

def dOmega (g : E → E →L[ℂ] E) (z v w u : E) : ℝ :=
  fderiv ℝ (fun y => fundamental g y w u) z v +
  fderiv ℝ (fun y => fundamental g y u v) z w +
  fderiv ℝ (fun y => fundamental g y v w) z u

structure ClosedHermitianMetric (g : E → E →L[ℂ] E) : Prop where
  smooth : ∃ U ∈ 𝓝 (0 : E), ContDiffOn ℝ ∞ g U
  symm : ∀ᶠ x in 𝓝 (0 : E), ∀ v w, Inner.inner ℂ (g x v) w = Inner.inner ℂ v (g x w)
  posdef : ∀ᶠ x in 𝓝 (0 : E), ∀ v, v ≠ 0 → 0 < (Inner.inner ℂ (g x v) v).re
  closed : ∀ v w u, dOmega g 0 v w u = 0

theorem invertible_of_posdef {A : E →L[ℂ] E}
    (h : ∀ v, v ≠ 0 → 0 < (Inner.inner ℂ (A v) v).re) : A.IsInvertible := by
  refine invertible_of_trivial_kernel _ (fun x hx => ?_)
  by_contra ne
  have t := h x ne
  rw [hx,inner_zero_left] at t
  exact lt_irrefl _ t

theorem inverse_transform {A B L : E →L[ℂ] E}
    (p : ∀ v, v ≠ 0 → 0 < (Inner.inner ℂ (A v) v).re)
    (q : ∀ v, v ≠ 0 → 0 < (Inner.inner ℂ (B v) v).re)
    (h : ∀ v u, Inner.inner ℂ (A v) u = Inner.inner ℂ (B (L v)) (L u)) :
    B.inverse = transform L A.inverse := by
  have l : L.IsInvertible := by
    refine invertible_of_trivial_kernel _ (fun x hx => ?_)
    by_contra ne
    have t := p x ne
    rw [h,hx,inner_zero_right] at t
    exact lt_irrefl _ t
  have i := invertible_of_posdef q
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨y,rfl⟩ := i.surjective v
  obtain ⟨x,rfl⟩ := l.surjective y
  have e : A x = ContinuousLinearMap.adjoint L (B (L x)) := by
    refine ext_inner_right ℂ fun u => ?_
    rw [ContinuousLinearMap.adjoint_inner_left,h]
  simp only [transform,ContinuousLinearMap.comp_apply,i.inverse_apply_self,← e,
    (invertible_of_posdef p).inverse_apply_self]

namespace ClosedHermitianMetric
variable {g : E → E →L[ℂ] E} (h : ClosedHermitianMetric g)
include h

theorem invertible : ∀ᶠ z in 𝓝 (0 : E), (g z).IsInvertible :=
  h.posdef.mono fun _ t => invertible_of_posdef t

theorem inverse_smooth :
    ∃ U ∈ 𝓝 (0 : E), ContDiffOn ℝ ∞ (fun z => (g z).inverse) U := by
  obtain ⟨U,u,v⟩ := h.smooth
  have u' : ∀ᶠ z in 𝓝 (0 : E), U ∈ 𝓝 z := eventually_eventually_nhds.mpr u
  refine ⟨{z | ContDiffAt ℝ ∞ (fun y => (g y).inverse) z},?_,fun x hx =>
    (show ContDiffAt ℝ ∞ (fun y => (g y).inverse) x from hx).contDiffWithinAt⟩
  change ∀ᶠ z in 𝓝 (0 : E), ContDiffAt ℝ ∞ (fun y => (g y).inverse) z
  filter_upwards [h.invertible,u'] with z hz hu
  exact ((hz.contDiffAt_map_inverse (n := ∞)).restrict_scalars ℝ).comp z (v.contDiffAt hu)

theorem inverse_symm :
    ∀ᶠ x in 𝓝 (0 : E), ∀ v w,
      Inner.inner ℂ ((g x).inverse v) w = Inner.inner ℂ v ((g x).inverse w) := by
  filter_upwards [h.invertible,h.symm] with x hx hs
  intro v w
  obtain ⟨y,rfl⟩ := hx.surjective v
  obtain ⟨z,rfl⟩ := hx.surjective w
  rw [hx.inverse_apply_self,hx.inverse_apply_self,hs]

theorem inverse_posdef :
    ∀ᶠ x in 𝓝 (0 : E), ∀ v, v ≠ 0 → 0 < (Inner.inner ℂ ((g x).inverse v) v).re := by
  filter_upwards [h.invertible,h.symm,h.posdef] with x hx hs hp
  intro v hv
  obtain ⟨y,rfl⟩ := hx.surjective v
  rw [hx.inverse_apply_self,← hs]
  exact hp y fun e => hv (by rw [e,map_zero])

omit [FiniteDimensional ℂ E] in
theorem deriv : HasFDerivAt g (fderiv ℝ g 0) 0 := by
  obtain ⟨U,u,v⟩ := h.smooth
  exact ((v.contDiffAt u).differentiableAt (by simp)).hasFDerivAt

end ClosedHermitianMetric

end LeanK6.Divisibility.Linearization
end

