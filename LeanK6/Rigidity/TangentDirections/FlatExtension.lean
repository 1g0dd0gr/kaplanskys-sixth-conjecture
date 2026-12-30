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

public import LeanK6.Rigidity.TangentDirections.Extension
public import LeanK6.Rigidity.TangentDirections.Reduction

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

namespace Family

variable {u : LocalFamily}

def Admissible (u : LocalFamily) (s : I) (z : ℂ) : Prop :=
  RegularAt (remainder u) (s,z) ∧ ‖derivative (remainder u) (s,z)‖ < allowance ∧
  (SmoothNear u → ContDiffAt ℝ ∞ (remainder u s) z) ∧
  (s = 0 ∨ s = 1 → Static u s → remainder u s z = 0)

theorem admissible (h : Family u) (s : I) :
    ∀ᶠ q in 𝓝 (s,(0:ℂ)), Admissible u q.1 q.2 := by
  have a (t : I) : ∀ᶠ z in 𝓝 (0 : ℂ), Static u t → remainder u t z = 0 := by
    by_cases e : Static u t
    · exact e.vanishing.mono fun _ he _ => he
    exact Eventually.of_forall fun _ hs => False.elim (e hs)
  have b : ∀ᶠ q in 𝓝 (s,(0:ℂ)), SmoothNear u → ContDiffAt ℝ ∞ (remainder u q.1) q.2 := by
    by_cases e : SmoothNear u
    · exact (e.remainder_smooth s).mono fun _ he _ => he
    exact Eventually.of_forall fun _ hs => False.elim (e hs)
  filter_upwards [h.regular_remainder s,h.small_remainder s allowance_pos,b,
    continuousAt_snd.tendsto.eventually (a 0),continuousAt_snd.tendsto.eventually (a 1)]
    with q hq hk hb h₀ h₁
  refine ⟨hq,hk,hb,?_⟩
  rintro (e|e)
  · rw [e]; exact h₀
  rw [e]
  exact h₁

theorem small_on (h : Family u) {r : ℝ}
    (hk : ∀ s z, ‖z‖ ≤ r → Admissible u s z) : SmallOn (remainder u) r := by
  refine ⟨h.origin_remainder,fun t z hz => (hk t z hz).1.joint,?_⟩
  intro t z w hz hw
  have mem {d : ℂ} : d ∈ Metric.closedBall (0 : ℂ) r ↔ ‖d‖ ≤ r := by
    rw [Metric.mem_closedBall,dist_zero_right]
  exact (convex_closedBall _ _).norm_image_sub_le_of_norm_fderiv_le
    (fun d hd => (hk t d (mem.mp hd)).1.slice.differentiableAt one_ne_zero)
    (fun d hd => (hk t d (mem.mp hd)).2.1.le) (mem.mpr hw) (mem.mpr hz)

theorem extend_remainder (h : Family u) (p : ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ F : PlaneFamily I, Extension p ρ (fun t d => d + remainder u t d) F ∧
      StaticEnds u F ∧ (SmoothNear u → ∀ t, PlaneRegular (F.move t)) := by
  obtain ⟨δ,hδ,a⟩ := uniform_germ (P := Admissible u) (h.admissible)
  let r := min δ ρ / 2
  have hr : 0 < r := half_pos (lt_min hδ hρ)
  have er : 2*r = min δ ρ := mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)
  have hr' : 2*r ≤ ρ := er.trans_le (min_le_right _ _)
  have hk (s : I) (z : ℂ) (hz : ‖z‖ ≤ 2*r) : Admissible u s z := by
    apply a s z
    rw [sub_zero]
    exact hz.trans (er.trans_le (min_le_left _ _))
  obtain ⟨F,k,e,d⟩ := (h.small_on hk).extend hr p ρ hr'
  exact ⟨F,k,fun t ht hs => e t (fun z hz => (hk t z hz).2.2.2 ht hs),
    fun hs t => d t (fun z hz => (hk t z hz).2.2.1 hs)⟩

end Family

end Tangent

end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
