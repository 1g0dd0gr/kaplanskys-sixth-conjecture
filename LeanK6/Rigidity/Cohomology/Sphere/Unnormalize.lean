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

public import LeanK6.Rigidity.Cohomology.Sphere.PuncturedTranslation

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
open scoped Classical unitInterval

namespace FramedMotion


open Topology Filter
open scoped OnePoint

namespace Punctured

variable {m : ℕ} {x y : Ordered (m+1)} {F : PlaneFamily I} {v : I → Ordered (m+1)}

theorem chart_germ_first (x y : Ordered (m+1)) (w : ℂ) :
    chart y (germ x y 0 w) = chart x w := by
  by_cases h : w = center x 0
  · rw [h,germ_center,chart_first,chart_first]
  have hn : germ x y 0 w ≠ center y 0 := by
    rw [germ,ne_eq,add_eq_left]
    exact mul_ne_zero (div_ne_zero (tangent_ne _ _) (tangent_ne _ _)) (sub_ne_zero.mpr h)
  rw [chart,chart,window_finite _ hn,window_finite _ h,OnePoint.coe_eq_coe,germ,add_sub_cancel_left]
  field_simp [tangent_ne]

def unnormalize (x : Ordered (m+1)) (v : I → Ordered (m+1)) (F : PlaneFamily I)
    (t : I) : Ambient := (chart (v t))⁻¹ * F.sphere t * chart x

theorem unnormalize_apply (x : Ordered (m+1)) (v : I → Ordered (m+1))
    (F : PlaneFamily I) (t : I) (z : TwoSphere) :
    unnormalize x v F t z = (chart (v t)).symm (F.sphere t (chart x z)) := rfl

theorem unnormalize_first (x : Ordered (m+1)) (v : I → Ordered (m+1))
    (F : PlaneFamily I) (s : I) :
    ∀ᶠ q : I × ℂ in 𝓝 (s,center x 0),
      unnormalize x v F q.1 q.2 = (germ x (v q.1) 0 q.2 : TwoSphere) := by
  obtain ⟨R,_,hR⟩ := F.support
  have he : chart x (center x 0) ∈ exterior R := (chart_first x).symm ▸ exterior_infty _
  have hc : Continuous (fun q : I × ℂ => chart x q.2) :=
    (chart x).continuous.comp (OnePoint.continuous_coe.comp continuous_snd)
  filter_upwards [(hc.continuousAt (x := (s,center x 0))).tendsto
    ((exterior_open R).mem_nhds he)] with q hq
  rw [unnormalize_apply]
  apply (chart _).symm_apply_eq.mpr
  rw [chart_germ_first]
  exact F.map_fixed hR _ _ hq

theorem unnormalize_succ (hc : Continuous v) (h : FractionalTrack x v F) (i : Fin m) (s : I) :
    ∀ᶠ q : I × ℂ in 𝓝 (s,center x i.succ),
      unnormalize x v F q.1 q.2 = (germ x (v q.1) i.succ q.2 : TwoSphere) := by
  let d (w : ℂ) := tangent x 0 / (w-center x 0) - point x i
  have hd : ContinuousAt d (center x i.succ) :=
    (continuousAt_const.div (continuousAt_id.sub continuousAt_const)
      (displacement_ne x i)).sub continuousAt_const
  have he : d (center x i.succ) = 0 := sub_self _
  let b (q : I × ℂ) := (q.1,d q.2)
  have hb : Tendsto b (𝓝 (s,center x i.succ)) (𝓝 (s,0)) := by
    have hh : ContinuousAt b (s,center x i.succ) :=
      continuousAt_fst.prodMk (hd.comp (f := Prod.snd) (continuousAt_snd (p := (s,center x i.succ))))
    simpa only [b,he] using hh.tendsto
  have hk : Continuous (fun q : I × ℂ => 1 + bend x (v q.1) i * q.2) :=
    continuous_const.add ((((bend_cont x i).comp hc).comp continuous_fst).mul continuous_snd)
  have hi := (hk.continuousAt (x := (s,0))).eventually_ne (y := 0) (by simp)
  have hn : center x i.succ ≠ center x 0 := sub_ne_zero.mp (displacement_ne x i)
  filter_upwards [hb.eventually (h i s),hb.eventually hi,
    (continuousAt_snd (p := (s,center x i.succ))).eventually_ne hn] with q hq hβ hw
  have hp : point x i + d q.2 = tangent x 0 / (q.2 - center x 0) := add_sub_cancel _ _
  have hp' : point x i + d q.2 ≠ 0 := hp.symm ▸
    div_ne_zero (tangent_ne _ _) (sub_ne_zero.mpr hw)
  have hz : back x i (d q.2) = q.2 := by
    rw [back,hp,div_div_cancel₀ (tangent_ne _ _),add_sub_cancel]
  have hx : chart x q.2 = ((point x i + d q.2 : ℂ) : TwoSphere) := by
    rw [hp,chart,window_finite _ hw]
  rw [unnormalize_apply,hx]
  apply (chart _).symm_apply_eq.mpr
  have hf := fractional_back x (v q.1) i hp' hβ
  rw [hz] at hf
  rw [hf]
  exact congrArg OnePoint.some hq

theorem FractionalTrack.transfer (h : FractionalTrack x v F) (hc : Continuous v) :
    Track x v (unnormalize x v F) := by
  refine ⟨?_,?_⟩
  · have hi := continuous_inverse (fun t => chart (v t)) (continuous_chart hc)
    exact hi.comp (continuous_fst.prodMk (F.continuous_sphere.comp
      (continuous_fst.prodMk ((chart x).continuous.comp continuous_snd))))
  intro i
  cases i using Fin.cases with
  | zero => exact unnormalize_first _ _ _
  | succ i => exact unnormalize_succ hc h i

end Punctured


end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
