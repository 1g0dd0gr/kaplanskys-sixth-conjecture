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

public import LeanK6.Rigidity.AnnularTwists.TubeNormal

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 8400
set_option maxRecDepth 4700

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
open Filter Topology Metric Set
open ColoredDisk ColoredDisk.FramedLifts Endpoint
open scoped Classical unitInterval ContDiff

namespace Tube

theorem uniform {X Y : Type*} [TopologicalSpace X] [MetricSpace Y]
    {K : Set X} (hK : IsCompact K) {b : Y} (P : X → Y → Prop)
    (h : ∀ x ∈ K, ∀ᶠ z in 𝓝 (x,b), P z.1 z.2) :
    ∃ r > 0, ∀ x ∈ K, ∀ y, dist y b ≤ r → P x y := by
  have a : K ×ˢ ({b} : Set Y) ⊆ interior {z : X × Y | P z.1 z.2} := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    have : y = b := hy
    subst y
    exact mem_interior_iff_mem_nhds.mpr (h x hx)
  obtain ⟨_,V,_,o,e,c,g⟩ := generalized_tube_lemma hK isCompact_singleton isOpen_interior a
  obtain ⟨r,hr,d⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (o.mem_nhds (c (mem_singleton b)))
  exact ⟨r,hr,fun x hx y hy => interior_subset
    (g (show (x,y) ∈ _ from ⟨e hx,d (mem_closedBall.mpr hy)⟩))⟩

def angles : Set ℝ := Icc (-Real.pi) Real.pi

theorem angle_mem (z : ℂ) : z.arg ∈ angles :=
  ⟨(Complex.neg_pi_lt_arg z).le,Complex.arg_le_pi z⟩

structure Width (γ : ℝ → ℂ) (S : Set ℂ) (r : ℝ) : Prop where
  pos : 0 < r
  local_data : ∀ t ∈ angles, ∀ s, |s| ≤ r →
    RegularAt (normal γ) (t,s) ∧ normal γ (t,s) ∉ S
  separate : ∀ t ∈ angles, ∀ u ∈ angles, ∀ s v, |s| ≤ r → |v| ≤ r →
    Curve.Separated γ (t,u) (s,v)

theorem Curve.width {γ : ℝ → ℂ} (h : Curve γ) {S : Set ℂ} (hc : IsClosed S)
    (ha : ∀ t, γ t ∉ S) : ∃ r : ℝ, Width γ S r := by
  have k : IsCompact angles := isCompact_Icc
  obtain ⟨b,hb,sep⟩ := uniform (b := 0) (k.prod k) (Curve.Separated γ)
    (fun p _ => h.separate p.1 p.2)
  obtain ⟨a,ha',reg⟩ := uniform (b := 0) k
    (fun t s => RegularAt (normal γ) (t,s) ∧ normal γ (t,s) ∉ S) (by
      intro t _
      refine ((h.regular_core t).nearby h.smooth_normal).and ?_
      have d : normal γ (t,0) ∈ Sᶜ := by rw [normal_zero]; exact ha t
      exact h.smooth_normal.continuous.continuousAt.eventually (hc.isOpen_compl.mem_nhds d))
  refine ⟨min a b,lt_min ha' hb,?_,?_⟩
  · intro t ht s hs
    exact reg t ht s (by simpa only [Real.dist_eq,sub_zero] using (le_min_iff.mp hs).1)
  intro t ht u hu s v hs hv
  apply sep (t,u) ⟨ht,hu⟩ (s,v)
  rw [dist_zero_right,Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs]
  exact ⟨(le_min_iff.mp hs).2,(le_min_iff.mp hv).2⟩

end Tube

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
end
