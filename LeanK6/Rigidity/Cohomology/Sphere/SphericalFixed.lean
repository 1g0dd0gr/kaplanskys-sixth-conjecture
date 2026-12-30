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

public import LeanK6.Rigidity.Cohomology.Sphere.BendingHomotopy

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

variable {m : ℕ} {x : Ordered (m+1)} {L : PlaneFamily I}

theorem Stationary.near_mark (h : Stationary (puncture m x) L) (i : Fin (m+1)) (s : I) :
    ∀ᶠ q : I × TwoSphere in 𝓝 (s,chart x (center x i)), L.sphere q.1 q.2 = q.2 := by
  cases i using Fin.cases with
  | zero =>
    rw [chart_first]
    obtain ⟨R,_,k⟩ := L.support
    filter_upwards [continuousAt_snd.tendsto ((exterior_open R).mem_nhds (exterior_infty _))]
      with q hq
    exact L.map_fixed k _ _ hq
  | succ i =>
    rw [chart_mark]
    obtain ⟨r,hr,k⟩ := uniform_germ (S := I) (z := 0)
      (P := fun t d => L.move t (center (puncture m x) i + d) = center (puncture m x) i + d) (h i)
    let U := OnePoint.some '' Metric.ball (point x i) r
    have ho : IsOpen U := OnePoint.isOpen_image_coe.mpr Metric.isOpen_ball
    have hm : (point x i : TwoSphere) ∈ U := Set.mem_image_of_mem _
      (Metric.mem_ball_self hr)
    filter_upwards [continuousAt_snd.tendsto (ho.mem_nhds hm)] with q hq
    obtain ⟨z,hz,he⟩ := (show q.2 ∈ U from hq)
    have hw := k q.1 (z-point x i) (by
      rw [sub_zero]
      exact le_of_lt (by rwa [Metric.mem_ball,dist_eq_norm] at hz))
    rw [center_puncture,add_sub_cancel] at hw
    rw [← he]
    exact congrArg OnePoint.some hw

def round (x : Ordered (m+1)) (L : PlaneFamily I) (s : I) : Ambient :=
  (chart x)⁻¹ * L.sphere s * chart x

theorem round_apply (x : Ordered (m+1)) (L : PlaneFamily I) (s : I) (z : TwoSphere) :
    round x L s z = (chart x).symm (L.sphere s (chart x z)) := rfl

theorem Stationary.track (h : Stationary (puncture m x) L) :
    Track x (fun _ : I => x) (round x L) := by
  refine ⟨(chart x).continuous_symm.comp (L.continuous_sphere.comp
    (continuous_fst.prodMk ((chart x).continuous.comp continuous_snd))),?_⟩
  intro i s
  have hc : Continuous fun q : I × ℂ => (q.1,chart x q.2) :=
    continuous_fst.prodMk ((chart x).continuous.comp (OnePoint.continuous_coe.comp continuous_snd))
  filter_upwards [(hc.continuousAt (x := (s,center x i))).tendsto.eventually
    (h.near_mark i s)] with q hq
  change L.sphere q.1 (chart x q.2) = chart x q.2 at hq
  rw [round_apply,hq,Homeomorph.symm_apply_apply,germ_refl]

theorem sphere_agree (f g : PlaneFamily I) {s t : I}
    (h : ∀ z, f.move s z = g.move t z) : f.sphere s = g.sphere t := by
  apply Homeomorph.ext
  intro w
  cases w using OnePoint.rec with
  | infty => rfl
  | coe z => exact congrArg OnePoint.some (h z)

theorem sphere_static (f : PlaneFamily I) {s : I} (h : ∀ z, f.move s z = z) :
    f.sphere s = 1 := by
  apply Homeomorph.ext
  intro w
  cases w using OnePoint.rec with
  | infty => rfl
  | coe z => exact congrArg OnePoint.some (h z)

variable {a : Path x x} {F : I → Ambient}

def curvature (a : Path x x) : C(I × I,Fin m → ℂ) where
  toFun q i := (1 - (q.1.val : ℂ)) * bend x (a q.2) i
  continuous_toFun := continuous_pi fun i =>
    (continuous_const.sub (Complex.continuous_ofReal.comp continuous_fst.subtypeVal)).mul
      (((bend_cont x i).comp a.continuous).comp continuous_snd)

theorem curvature_zero (a : Path x x) (t : I) (i : Fin m) :
    curvature a (0,t) i = bend x (a t) i := by
  change (1 - (↑(0:ℝ) : ℂ)) * _ = _
  rw [Complex.ofReal_zero,sub_zero,one_mul]

theorem curvature_start (a : Path x x) (s : I) (i : Fin m) :
    curvature a (s,0) i = 0 := by
  change _ * bend x (a 0) i = 0
  rw [a.source,bend_self,mul_zero]

theorem curvature_end (a : Path x x) (s : I) (i : Fin m) :
    curvature a (s,1) i = 0 := by
  change _ * bend x (a 1) i = 0
  rw [a.target,bend_self,mul_zero]

theorem curvature_one (a : Path x x) (t : I) (i : Fin m) :
    curvature a (1,t) i = 0 := by
  change (1 - (↑(1:ℝ) : ℂ)) * _ = _
  rw [Complex.ofReal_one,sub_self,zero_mul]

theorem from_null (hf : Track x a F) (h₀ : F 0 = 1)
    (H : (a.map (puncture m).continuous).Homotopic (Path.refl _)) :
    Relative x x (F 1) 1 := by
  obtain ⟨H⟩ := H
  let v : C(I × I,Ordered m) := ⟨H,H.continuous⟩
  have v₀ (s : I) : v (s,0) = puncture m x :=
    (show v (s,0) = puncture m (a 0) from H.prop _ _ (by simp)).trans
      (congrArg (puncture m) a.source)
  have v₁ (s : I) : v (s,1) = puncture m x :=
    (show v (s,1) = puncture m (a 1) from H.prop _ _ (by simp)).trans
      (congrArg (puncture m) a.target)
  have vc (t : I) : v (1,t) = puncture m x := H.apply_one t
  have va (t : I) : v (0,t) = puncture m (a t) := H.apply_zero t
  let f := normalized a.continuous hf
  obtain ⟨G,hG₀,hG₁,hG⟩ := corrected (puncture m x) v (curvature a) v₀
    (curvature_start a) vc (curvature_one a)
  have he : LocalForm (puncture m x) (fun t => v (0,t)) (fun t => curvature a (0,t)) f := by
    intro i t
    simp only [va,curvature_zero,center_puncture,tangent_puncture]
    exact normalized_near a.continuous hf i t
  obtain ⟨L,l,r,k⟩ := straighten hG he hG₀ hG₁
    (normalized_id a.continuous hf a.source h₀) v₁ (curvature_end a)
  refine ⟨round x L,?_,?_,k.track⟩
  · rw [round,sphere_agree L f l]
    have eq : f.sphere 1 = conjugate x (a 1) (F 1) := normalized_sphere a.continuous hf _
    rw [eq,a.target,conjugate,mul_assoc,mul_assoc,inv_mul_cancel,mul_one,inv_mul_cancel_left]
  rw [round,sphere_static _ r,mul_one,inv_mul_cancel]

end Punctured

end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
