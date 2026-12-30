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

public import LeanK6.Rigidity.Cohomology.Sphere.Mark
public import LeanK6.Rigidity.Cohomology.Sphere.MeromorphicRatio
public import LeanK6.Rigidity.Cohomology.Sphere.SNCJetHomotopy

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
A common disk for finitely many meromorphic frames, and their simultaneous winding
classes on every sufficiently small circle.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.Mark
open LeanK6.PeriodMaps.Atlas LeanK6.PeriodMaps.Atlas.PathClasses
open Set Filter Metric
open scoped Topology unitInterval
set_option maxHeartbeats 1350000
set_option maxRecDepth 4950
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

variable {J : Type*} {f : J → ℂ → ℂ}

structure FrameLaurent (f : J → ℂ → ℂ) where
  exp : J → ℤ
  factor : J → ℂ → ℂ
  radius : ℝ
  radius_pos : 0 < radius
  data j : MeromorphicFrameRatio (f j) radius (exp j) (factor j)

theorem frameLaurent_of_germs [Finite J] (mer : ∀ j, MeromorphicAt (f j) 0)
    (ne : ∀ᶠ t in 𝓝[≠] (0:ℂ), ∀ j, f j t ≠ 0) : Nonempty (FrameLaurent f) := by
  obtain ⟨a,u,R,hR,info⟩ := exists_sphereLaurent_finite mer (Filter.eventually_all.mp ne)
  exact ⟨⟨a,u,R,hR,fun j => (info j).2.2 R hR le_rfl⟩⟩

variable (D : FrameLaurent f)

noncomputable def FrameLaurent.unitFactor (j : J) (t : ℂ) : ℂˣ := by
  classical
  exact if h : t ∈ ball (0:ℂ) D.radius then (D.data j).unit ⟨t,h⟩ else 1

theorem FrameLaurent.unitFactor_val (j : J) {t : ℂ} (h : t ∈ ball (0:ℂ) D.radius) :
    (D.unitFactor j t : ℂ) = D.factor j t := by
  unfold FrameLaurent.unitFactor
  rw [dite_eq_left h]
  exact (D.data j).coe_unit _

theorem FrameLaurent.unitFactor_continuous (j : J) :
    ContinuousOn (D.unitFactor j) (ball (0:ℂ) D.radius) := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply Units.isEmbedding_val₀.continuous_iff.mpr
  have e : ((↑) : ℂˣ → ℂ) ∘ (ball (0:ℂ) D.radius).domRestrict (D.unitFactor j) =
      (ball (0:ℂ) D.radius).domRestrict (D.factor j) := by
    funext x
    exact D.unitFactor_val j x.property
  rw [e]
  exact continuousOn_iff_continuous_domRestrict.mp (D.data j).analytic.continuousOn

theorem FrameLaurent.eq_factor_units (j : J) {t : ℂ}
    (ht : t ∈ ball (0:ℂ) D.radius) (hn : t ≠ 0) :
    f j t = t^(D.exp j) * (D.unitFactor j t : ℂ) := by
  rw [D.unitFactor_val j ht]
  exact (D.data j).eq_mul t ht hn

variable {z : ℂˣ} (γ : Path z z) (inside : ∀ t : I, (γ t : ℂ) ∈ ball (0:ℂ) D.radius)

def FrameLaurent.normalizedFrames : Path (1 : J → ℂˣ) 1 :=
  Path.pi (χ:=fun _ : J => ℂˣ) (as:=1) (bs:=1) fun j =>
    frameOn γ (D.exp j) (D.unitFactor j) (D.unitFactor_continuous j) inside

theorem FrameLaurent.normalizedFrames_val (t : I) (j : J) :
    (D.normalizedFrames γ inside t j : ℂ) = f j (γ t : ℂ) / f j (z : ℂ) := by
  have zmem : (z : ℂ) ∈ ball (0:ℂ) D.radius := by simpa only [γ.source] using! inside 0
  change ((frameOn γ (D.exp j) (D.unitFactor j) (D.unitFactor_continuous j) inside t : ℂˣ) : ℂ) = _
  rw [frameOn_apply,Units.val_div_eq_div_val,Units.val_mul,Units.val_mul,
    Units.val_zpow_eq_zpow_val,Units.val_zpow_eq_zpow_val,
    ←D.eq_factor_units j (inside t) (γ t).ne_zero,←D.eq_factor_units j zmem z.ne_zero]

theorem FrameLaurent.winding :
    loop (D.normalizedFrames γ inside) =
      PathClasses.pi (Y:=fun _ : J => ℂˣ) 1 (fun j => loop (normalize γ) ^ D.exp j) :=
  frames_winding_on γ D.exp D.unitFactor D.unitFactor_continuous inside (convex_ball 0 _)

def radiusUnit (r : ℝ) (hr : 0 < r) : ℂˣ :=
  Units.mk0 (r : ℂ) (by exact_mod_cast hr.ne')

theorem positive_norm (r : ℝ) (hr : 0 < r) (t : I) :
    ‖(positive (radiusUnit r hr) t : ℂ)‖ = r := by
  rw [positive_apply,Units.val_mul,Circle.toUnits_apply]
  change ‖(r:ℂ)*(Circle.exp (2 * Real.pi * (t : ℝ)) : ℂ)‖ = r
  rw [norm_mul,Circle.norm_coe,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr.le]

theorem FrameLaurent.positive_winding (r : ℝ) (hr : 0 < r) (lt : r < D.radius) :
    ∃ p : Path (1 : J → ℂˣ) 1,
      (∀ t j, (p t j : ℂ) = f j (positive (radiusUnit r hr) t : ℂ) / f j (r : ℂ)) ∧
      loop p = PathClasses.pi (Y:=fun _ : J => ℂˣ) 1 (fun j => loop (positive 1) ^ D.exp j) := by
  let γ := positive (radiusUnit r hr)
  have hγ (t : I) : (γ t : ℂ) ∈ ball (0:ℂ) D.radius := by
    rwa [mem_ball,dist_zero_right,positive_norm r hr t]
  refine ⟨D.normalizedFrames γ hγ,(fun t j => D.normalizedFrames_val γ hγ t j),?_⟩
  rw [D.winding]
  change PathClasses.pi (Y:=fun _ : J => ℂˣ) 1 (fun j => loop (normalize (positive (radiusUnit r hr))) ^ D.exp j) = _
  rw [normalize_positive]

/-- One set of exponents computes the normalized frame classes on all sufficiently small
positive circles. -/
theorem simultaneous_meromorphic_winding [Finite J]
    (mer : ∀ j, MeromorphicAt (f j) 0)
    (ne : ∀ᶠ t in 𝓝[≠] (0:ℂ), ∀ j, f j t ≠ 0) :
    ∃ D : FrameLaurent f, ∀ (r : ℝ) (hr : 0 < r), r < D.radius →
      ∃ p : Path (1 : J → ℂˣ) 1,
        (∀ t j, (p t j : ℂ) = f j (positive (radiusUnit r hr) t : ℂ) / f j (r : ℂ)) ∧
        loop p = PathClasses.pi (Y:=fun _ : J => ℂˣ) 1 (fun j => loop (positive 1) ^ D.exp j) := by
  obtain ⟨D⟩ := frameLaurent_of_germs mer ne
  exact ⟨D,D.positive_winding⟩

end LeanK6.PeriodMaps.Sphere.Geo.Mark
end


/-! Common radius for the analytic mark homotopy and Laurent frame
winding after the projective change of coordinate. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.Cluster
open Set Filter Metric
open scoped Topology
set_option maxHeartbeats 850000
set_option linter.unusedSectionVars false

variable {J : Type*} [Fintype J] {x : J → ℂ → ℂ}
  (A : Gauged x) (T : ExpansionData A.mark) (v : Option J → ℂ → ℂ)

theorem Gauged.common_frame_radius (mer : ∀i, MeromorphicAt (v i) 0)
    (ne : ∀ᶠ t in 𝓝[≠] (0:ℂ), ∀i, v i t ≠ 0) :
    ∃ (F : Mark.FrameLaurent (A.moveFrame v)) (R : ℝ), 0 < R ∧
      ∀ r : ℝ, 0 < r → r ≤ R → T.Valid r ∧ r < F.radius ∧
        ∀ t ∈ ball (0:ℂ) r, t ≠ 0 → ∀ i,
          x i t ≠ A.c ∧ A.mark (some i) t = mobius A.c (x i t) := by
  obtain ⟨F⟩ := Mark.frameLaurent_of_germs (A.frames_meromorphic v mer) (A.frames_nonzero v ne)
  obtain ⟨s,vs⟩ := T.linearHomotopy
  obtain ⟨u,hu,hchart⟩ := A.nearby
  let R := min s (min (F.radius/2) u)
  have Rp : 0 < R := lt_min vs.1 (lt_min (half_pos F.radius_pos) hu)
  refine ⟨F,R,Rp,fun r hr le => ?_⟩
  refine ⟨T.valid_mono vs hr (le.trans (min_le_left _ _)),?_,?_⟩
  · exact lt_of_le_of_lt (le.trans ((min_le_right _ _).trans (min_le_left _ _))) (half_lt_self F.radius_pos)
  · intro t ht hn
    exact (hchart t (ball_subset_ball (le.trans ((min_le_right _ _).trans (min_le_right _ _))) ht) hn).2

end LeanK6.PeriodMaps.Sphere.Geo.Cluster
end
