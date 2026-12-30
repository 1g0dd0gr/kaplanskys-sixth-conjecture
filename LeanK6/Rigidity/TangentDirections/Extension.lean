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

public import LeanK6.Rigidity.TangentDirections.Cutoff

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
open ColoredDisk ColoredDisk.FramedLifts Endpoint
open scoped Classical unitInterval ContDiff

namespace FramedMotion
open Topology Filter

namespace Tangent

open Local

structure Extension (p : ℂ) (ρ : ℝ) (u : LocalFamily) (F : PlaneFamily I) : Prop where
  far : ∀ t z, ρ ≤ ‖z-p‖ → F.move t z = z
  near : ∀ s : I, ∀ᶠ q in 𝓝 (s,(0:ℂ)),
    F.move q.1 (p+q.2) = p + u q.1 q.2

namespace Extension

variable {p : ℂ} {ρ : ℝ} {u v : LocalFamily} {F G : PlaneFamily I}

theorem center_eq (h : Extension p ρ u F) (s : I) (hs : u s 0 = 0) : F.move s p = p := by
  simpa only [hs,add_zero] using (h.near s).self_of_nhds

theorem comp (h : Extension p ρ u F) (k : Extension p ρ v G) (hv : ∀ t, v t 0 = 0) :
    Extension p ρ (fun t => u t ∘ v t) (F.comp G) := by
  refine ⟨fun t z hz => ?_,fun s => ?_⟩
  · change F.move t (G.move t z) = _
    rw [k.far _ _ hz,h.far _ _ hz]
  let b (q : I × ℂ) := (q.1,G.move q.1 (p+q.2) - p)
  have cb : Continuous b :=
    continuous_fst.prodMk ((G.continuous.comp
      (continuous_fst.prodMk (continuous_const.add continuous_snd))).sub continuous_const)
  have tb : Tendsto b (𝓝 (s,0)) (𝓝 (s,0)) := by
    simpa only [b,add_zero,k.center_eq s (hv s),sub_self]
      using (cb.continuousAt (x := (s,0))).tendsto
  filter_upwards [k.near s,tb.eventually (h.near s)] with q he hq
  change F.move q.1 (G.move q.1 (p+q.2)) = _
  simpa only [b,he,add_sub_cancel_left,Function.comp_apply] using hq

end Extension

structure SmallOn (W : LocalFamily) (R : ℝ) : Prop where
  origin : ∀ t, W t 0 = 0
  joint : ∀ t z, ‖z‖ ≤ R → ContinuousAt (Function.uncurry W) (t,z)
  size : ∀ t z w, ‖z‖ ≤ R → ‖w‖ ≤ R → ‖W t z - W t w‖ ≤ allowance * ‖z-w‖

theorem SmallOn.extend {W : LocalFamily} {r : ℝ} (hr : 0 < r)
    (h : SmallOn W (2*r)) (p : ℂ) (ρ : ℝ) (hρ : 2*r ≤ ρ) :
    ∃ F : PlaneFamily I, Extension p ρ (fun t z => z + W t z) F ∧
      (∀ t, (∀ z, ‖z‖ ≤ 2*r → W t z = 0) → ∀ z, F.move t z = z) ∧
      ∀ t, (∀ z, ‖z‖ ≤ 2*r → ContDiffAt ℝ ∞ (W t) z) → PlaneRegular (F.move t) := by
  let v (z : ℂ) := cap r (z-p)
  let g (t : I) (z : ℂ) := z + W t (v z)
  have hv : ContDiff ℝ ∞ v := (cap_smooth r).comp (contDiff_id.sub contDiff_const)
  have b (z : ℂ) : ‖v z‖ ≤ 2*r := cap_bound hr _
  have far (t : I) (z : ℂ) (hz : ρ ≤ ‖z-p‖) : g t z = z := by
    rw [show g t z = z + W t (cap r (z-p)) from rfl,cap_outer hr (hρ.trans hz),h.origin,add_zero]
  have hc : Continuous (fun q : I × ℂ => g q.1 q.2) := by
    rw [continuous_iff_continuousAt]
    intro q
    exact continuousAt_snd.add ((h.joint _ _ (b q.2)).comp
      (f := fun q : I × ℂ => (q.1,v q.2))
      (continuousAt_fst.prodMk (hv.continuous.continuousAt.comp continuousAt_snd)))
  have hk (t : I) (z w : ℂ) :
      ‖(W t ∘ v) z - (W t ∘ v) w‖ ≤ allowance * bound * ‖z-w‖ := by
    refine (h.size _ _ _ (b z) (b w)).trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ allowance_pos.le
    simpa only [sub_sub_sub_cancel_right] using cap_sub hr (z-p) (w-p)
  have hr₀ := (mul_pos allowance_pos bound_pos).le
  have hb (t : I) : Function.Bijective (g t) :=
    perturb_bijective (f := W t ∘ v) hr₀ allowance_mul (hk t)
  have hs : ∃ R : ℝ, 0 < R ∧ ∀ t z, R ≤ ‖z‖ → g t z = z := by
    have hρ' : 0 < ρ := (mul_pos two_pos hr).trans_le hρ
    refine ⟨ρ+‖p‖,by positivity,fun t z hz => far _ _ ?_⟩
    exact (le_sub_iff_add_le.mpr hz).trans (norm_sub_norm_le z p)
  refine ⟨⟨g,hc,hb,hs⟩,⟨far,fun s => ?_⟩,fun t ht z => ?_,fun t ht => ?_⟩
  · filter_upwards [continuousAt_snd.tendsto (Metric.closedBall_mem_nhds _ hr)] with q hq
    change q.2 ∈ Metric.closedBall (0:ℂ) r at hq
    rw [Metric.mem_closedBall,dist_zero_right] at hq
    rw [show g q.1 (p+q.2) = p+q.2 + W q.1 (cap r (p+q.2-p)) from rfl,
      add_sub_cancel_left,cap_inner hr hq,add_assoc]
  · change g t z = z
    rw [show g t z = z + W t (v z) from rfl,ht _ (b z),add_zero]
  apply PlaneRegular.perturbation (f := W t ∘ v) _ hr₀ allowance_mul (hk t)
  rw [contDiff_iff_contDiffAt]
  exact fun z => (ht _ (b z)).comp (f := v) z hv.contDiffAt

end Tangent

end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
