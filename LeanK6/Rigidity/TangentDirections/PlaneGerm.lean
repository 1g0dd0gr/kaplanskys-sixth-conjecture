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

public import LeanK6.Rigidity.TangentDirections.PlaneRelative
public import LeanK6.Rigidity.TangentDirections.Families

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
open scoped Classical unitInterval ContDiff

namespace FramedMotion
open Topology Filter

namespace PlaneFlow

open Metric Tangent

theorem Family_bound {u : LocalFamily} (h : Family u) (t : I) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ q : I × ℂ in 𝓝 (t,0), ‖u q.1 q.2 - fderiv ℝ (u t) 0 q.2‖ ≤ ε * ‖q.2‖ := by
  have a : ∀ᶠ q in 𝓝 (t,(0:ℂ)), dist (derivative u q) (derivative u (t,0)) ≤ ε :=
    (h.at_zero t).variation.preimage_mem_nhds (closedBall_mem_nhds _ he)
  obtain ⟨δ,hδ,k⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ((h.regular t).and a)
  filter_upwards [closedBall_mem_nhds (t,(0:ℂ)) hδ] with q hq
  rw [mem_closedBall,Prod.dist_eq,max_le_iff] at hq
  have m (z : ℂ) (hz : z ∈ closedBall (0:ℂ) δ) : (q.1,z) ∈ closedBall (t,(0:ℂ)) δ := by
    rw [mem_closedBall,Prod.dist_eq]
    exact max_le hq.1 hz
  have r := (convex_closedBall (0:ℂ) δ).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := u q.1) (f' := fderiv ℝ (u q.1)) (φ := fderiv ℝ (u t) 0) (C := ε)
    (fun z hz => (((k (m z hz)).1.slice.differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt))
    (fun z hz => by
      have e := (k (m z hz)).2
      rw [dist_eq_norm] at e
      exact e)
    (mem_closedBall_self hδ.le) (show q.2 ∈ closedBall (0:ℂ) δ from hq.2)
  simpa only [h.origin,sub_zero] using r

theorem arc_of_family {H : PlaneFamily I} {p v : ℂ} {u : LocalFamily}
    (h : Family u) (hv : v ≠ 0) (d : ∀ t, fderiv ℝ (u t) 0 v = v)
    (near : ∀ t : I, ∀ᶠ q in 𝓝 (t,(0:ℂ)), H.move q.1 (p+q.2) = p + u q.1 q.2) :
    ∃ W, Arc H.move p v W := by
  let V (q : I × I) := if q.2 = 0 then v else
    (q.2:ℝ)⁻¹ • (H.move q.1 (p + (q.2:ℝ) • v) - p)
  have e (t s : I) : H.move t (p + (s:ℝ) • v) = p + (s:ℝ) • V (t,s) := by
    by_cases hs : s = 0
    · subst s
      simpa [h.origin] using (near t).self_of_nhds
    simp [V,hs]
  refine ⟨V,?_,fun t => ite_eq_left rfl,e⟩
  rw [continuous_iff_continuousAt]
  rintro ⟨t,s⟩
  by_cases hs : s = 0
  · subst s
    change Tendsto V (𝓝 (t,0)) (𝓝 (V (t,0)))
    rw [show V (t,0) = v from ite_eq_left rfl,Metric.tendsto_nhds]
    intro ε hε
    have hv' := norm_pos_iff.mpr hv
    obtain ⟨η,hη,hl⟩ := exists_between (div_pos hε hv')
    have g : Tendsto (fun q : I × I => (q.1,(q.2:ℝ) • v)) (𝓝 (t,0)) (𝓝 (t,(0:ℂ))) := by
      have a : Continuous fun q : I × I => (q.1,(q.2:ℝ) • v) :=
        continuous_fst.prodMk (continuous_snd.subtypeVal.smul continuous_const)
      simpa using (a.continuousAt (x := (t,0))).tendsto
    filter_upwards [g.eventually (near t),g.eventually (Family_bound h t hη)] with q hm hb
    by_cases hs : q.2 = 0
    · simpa [V,hs] using hε
    have hz := unitInterval.coe_ne_zero.mpr hs
    have eq : u q.1 ((q.2:ℝ) • v) = (q.2:ℝ) • V q := add_left_cancel (hm.symm.trans (e _ _))
    change ‖u q.1 ((q.2:ℝ) • v) - fderiv ℝ (u t) 0 ((q.2:ℝ) • v)‖ ≤ η * ‖(q.2:ℝ) • v‖ at hb
    rw [eq,map_smul,d,←smul_sub,norm_smul,norm_smul,mul_left_comm η] at hb
    rw [dist_eq_norm]
    exact (le_of_mul_le_mul_left hb (norm_pos_iff.mpr hz)).trans_lt ((lt_div_iff₀ hv').mp hl)
  have c : Continuous (fun q : I × I => H.move q.1 (p + (q.2:ℝ) • v) - p) :=
    (H.continuous.comp (continuous_fst.prodMk (continuous_const.add
      (continuous_snd.subtypeVal.smul continuous_const)))).sub continuous_const
  have b := (continuous_snd.subtypeVal.continuousAt (x := (t,s))).inv₀
    (unitInterval.coe_ne_zero.mpr hs)
  apply (b.smul c.continuousAt).congr_of_eventuallyEq
  filter_upwards [continuousAt_snd.eventually (isOpen_ne.mem_nhds hs)] with q hq
  exact ite_eq_right hq

end PlaneFlow

end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
