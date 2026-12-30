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
public import LeanK6.SphereIntegrality.NormDeformations.Circle
public import Mathlib.Analysis.Convex.Topology

@[expose] public section
noncomputable section
namespace SphereIntegrality
open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 6200
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Tilt
open Set Metric
open scoped RealInnerProductSpace

theorem line_lower (f : ℝ → ℝ) (c : ContinuousOn f (Icc 0 1))
    (lo : ∀ t ∈ Icc (0:ℝ) 1, ∃ b : ℝ, ∀ᶠ s in 𝓝 t, f t+(s-t)*b ≤ f s)
    {m : ℝ} (p : ∀ᶠ t in 𝓝 (0:ℝ), f 0+t*m ≤ f t) :
    f 0 + m ≤ f 1 := by
  by_contra! bad
  let δ := (f 0 + m - f 1)/4
  have δ₀ : 0 < δ := by unfold δ; linarith
  let g := fun t : ℝ => f t - t*m + δ*(t^2+t)
  have c' : ContinuousOn g (Icc 0 1) := by unfold g; fun_prop
  have r : g 1 < g 0 := by unfold g δ; linarith
  obtain ⟨x,hx,h⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) c'
  have hr : x < 1 := hx.2.lt_of_ne (by
    rintro rfl
    exact r.not_ge (h (show (0:ℝ) ∈ Icc 0 1 by simp)))
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hl : 0 < x := by
    obtain ⟨t,t₀,u,v⟩ := (ht.and ((p.and (show ∀ᶠ t in 𝓝 (0:ℝ), t < 1 from gt_mem_nhds one_pos)).filter_mono
      nhdsWithin_le_nhds)).exists
    have a : g t ≤ g x := h ⟨t₀.le,v.le⟩
    refine hx.1.lt_of_ne ?_
    intro z
    rw [← z] at a
    unfold g at a
    linarith [show 0 < δ * (t^2+t) by positivity]
  obtain ⟨b,hb⟩ := lo x hx
  have step : ∀ᶠ y in 𝓝 x, f x + (y-x)*b ≤ f y ∧ g y ≤ g x := by
    filter_upwards [hb,Icc_mem_nhds hl hr] with y hy h' using ⟨hy,h h'⟩
  have u : Tendsto (fun t : ℝ => x+t) (𝓝[>] 0) (𝓝 x) := by
    simpa only [add_zero,id_eq] using (tendsto_const_nhds (x:=x)).add
      (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds)
  have v : Tendsto (fun t : ℝ => x-t) (𝓝[>] 0) (𝓝 x) := by
    simpa only [sub_zero,id_eq] using (tendsto_const_nhds (x:=x)).sub
      (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds)
  obtain ⟨t,t₀,⟨a₁,a₂⟩,b₁,b₂⟩ := (ht.and ((u.eventually step).and (v.eventually step))).exists
  unfold g at a₂ b₂
  linarith only [a₁,a₂,b₁,b₂,show 0 < δ*t^2 by positivity]

theorem plane_lower {R : ℝ} {f : ℂ → ℝ}
    (c : ∀ x, ‖x‖ < R → ContinuousAt f x)
    (lo : ∀ x, ‖x‖ < R → ∃ q : ℂ, ∀ᶠ y in 𝓝 x, f x+⟪y-x,q⟫ ≤ f y)
    {x y q : ℂ} (hx : ‖x‖ < R) (hy : ‖y‖ < R)
    (e : ∀ᶠ v in 𝓝 x, f x+⟪v-x,q⟫ ≤ f v) :
    f x + ⟪y-x,q⟫ ≤ f y := by
  let g (t : ℝ) := t • (y-x)+x
  have cg : Continuous g := by unfold g; fun_prop
  have start : g 0 = x := by simp [g]
  have finish : g 1 = y := by simp [g]
  have bd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖g t‖ < R := by
    rw [← dist_zero_right,← mem_ball]
    apply (convex_ball (0:ℂ) R).segment_subset (x := x) (y := y)
      (by rwa [mem_ball,dist_zero_right]) (by rwa [mem_ball,dist_zero_right])
    rw [segment_eq_image_lineMap]
    exact ⟨t,ht,AffineMap.lineMap_apply_module' _ _ _⟩
  suffices h : f (g 0) + ⟪y-x,q⟫ ≤ f (g 1) by rwa [start,finish] at h
  apply line_lower (f ∘ g)
  · exact fun t ht => ((c _ (bd t ht)).comp cg.continuousAt).continuousWithinAt
  · intro t ht
    obtain ⟨r,hr⟩ := lo _ (bd t ht)
    refine ⟨⟪y-x,r⟫,?_⟩
    filter_upwards [(cg.tendsto t).eventually hr] with s hs
    have eq : g s - g t = (s-t) • (y-x) := by simp [g,sub_smul]
    rwa [eq,real_inner_smul_left] at hs
  · have l : Tendsto g (𝓝 0) (𝓝 x) := start ▸ cg.tendsto 0
    filter_upwards [l.eventually e] with t ht
    change f (g 0) + _ ≤ f (g t)
    rw [start,← real_inner_smul_left]
    simpa [g] using ht

end Tilt
end SphereIntegrality
end
