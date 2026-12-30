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

structure Coordinates (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  f : E → E
  g : E → E
  f_zero : f 0 = 0
  g_zero : g 0 = 0
  f_near : ∀ᶠ z in 𝓝 (0 : E), ContDiffAt ℂ ∞ f z
  g_near : ∀ᶠ z in 𝓝 (0 : E), ContDiffAt ℂ ∞ g z
  left : ∀ᶠ z in 𝓝 (0 : E), g (f z) = z
  right : ∀ᶠ z in 𝓝 (0 : E), f (g z) = z

namespace Coordinates

section
variable [FiniteDimensional ℂ E]
local instance : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
variable (F : E → E) (h0 : F 0 = 0)
    (h : ∀ᶠ z in 𝓝 (0 : E), ContDiffAt ℂ ∞ F z)
    (L : E ≃L[ℂ] E) (d : HasFDerivAt F (L : E →L[ℂ] E) 0)

def ofDeriv : Coordinates E :=
  let e : OpenPartialHomeomorph E E :=
    h.self_of_nhds.toOpenPartialHomeomorph F d (by simp)
  have s : 0 ∈ e.source := h.self_of_nhds.mem_toOpenPartialHomeomorph_source d (by simp)
  have t : 0 ∈ e.target := h0 ▸ e.map_source s
  have z : e.symm 0 = 0 := (congrArg e.symm h0.symm).trans (e.left_inv s)
  have w : Tendsto e.symm (𝓝 0) (𝓝 0) := by
    simpa only [z] using (e.symm.continuousAt t).tendsto
  have i : (fderiv ℂ F 0).IsInvertible := ⟨L,d.fderiv.symm⟩
  have c : ContinuousAt (fderiv ℂ F) 0 :=
    (h.self_of_nhds.fderiv_right (m:=∞) (by simp)).continuousAt
  { f := F
    g := e.symm
    f_zero := h0
    g_zero := z
    f_near := h
    g_near := by
      filter_upwards [e.open_target.mem_nhds t, w.eventually h,
        w.eventually (c.tendsto.eventually i.eventually_nhds)] with y hy hu hv
      obtain ⟨A,hA⟩ := hv
      refine e.contDiffAt_symm (f₀' := A) hy ?_ hu
      rw [hA]
      exact (hu.differentiableAt (by simp)).hasFDerivAt
    left := (e.open_source.eventually_mem s).mono fun _ m => e.left_inv m
    right := (e.open_target.eventually_mem t).mono fun _ m => e.right_inv m }

end

variable (c : Coordinates E)

theorem f_tendsto : Tendsto c.f (𝓝 0) (𝓝 0) := by
  simpa only [c.f_zero] using c.f_near.self_of_nhds.continuousAt.tendsto

theorem g_tendsto : Tendsto c.g (𝓝 0) (𝓝 0) := by
  simpa only [c.g_zero] using c.g_near.self_of_nhds.continuousAt.tendsto

def symm : Coordinates E :=
  ⟨c.g,c.f,c.g_zero,c.f_zero,c.g_near,c.f_near,c.right,c.left⟩

theorem left_jacobian :
    ∀ᶠ z in 𝓝 (0 : E), fderiv ℂ c.g (c.f z) * fderiv ℂ c.f z = 1 := by
  have eq : c.g ∘ c.f =ᶠ[𝓝 0] id := c.left
  filter_upwards [c.f_near,c.f_tendsto.eventually c.g_near,eventually_eventually_nhds.mpr eq]
    with z hz hu hv
  have h := (hu.differentiableAt (by simp)).hasFDerivAt.comp z
    (hz.differentiableAt (by simp)).hasFDerivAt
  exact h.unique ((hasFDerivAt_id (𝕜:=ℂ) z).congr_of_eventuallyEq hv)

theorem right_jacobian :
    ∀ᶠ z in 𝓝 (0 : E), fderiv ℂ c.f (c.g z) * fderiv ℂ c.g z = 1 :=
  c.symm.left_jacobian

end Coordinates

end LeanK6.Divisibility.Linearization
end

