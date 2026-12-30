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

public import LeanK6.Rigidity.Cohomology.Sphere.RelativeSphere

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

variable {m : ℕ} {x y : Ordered (m+1)} {f : Ambient}

def conjugate (x y : Ordered (m+1)) (f : Ambient) : Ambient :=
  chart y * f * (chart x)⁻¹

theorem conjugate_apply (x y : Ordered (m+1)) (f : Ambient) (w : TwoSphere) :
    conjugate x y f w = chart y (f ((chart x).symm w)) := rfl

theorem conjugate_refl (x : Ordered (m+1)) : conjugate x x 1 = 1 := by
  rw [conjugate,mul_one,mul_inv_cancel]

theorem conjugate_infty (h : AffineAt x y f) : conjugate x y f ∞ = ∞ := by
  have e : (chart x).symm ∞ = (center x 0 : TwoSphere) :=
    (chart x).symm_apply_eq.mpr (chart_first x).symm
  rw [conjugate_apply,e,h.mark,chart_first]

theorem conjugate_mark (h : AffineAt x y f) (i : Fin m) :
    conjugate x y f (point x i) = (point y i : TwoSphere) := by
  rw [conjugate_apply,chart_symm_mark,h.mark,chart_mark]

theorem chart_symm_nonzero (x : Ordered (m+1)) {w : ℂ} (hw : w ≠ 0) :
    (chart x).symm w = (↑(center x 0 + tangent x 0/w) : TwoSphere) :=
  window_symm_finite _ hw

theorem conjugate_far {r : ℝ} (hr : 0 < r)
    (hf : ∀ z, ‖z-center x 0‖ ≤ r → f z = (germ x y 0 z : TwoSphere))
    (w : ℂ) (hw : ‖tangent x 0‖/r ≤ ‖w‖) :
    conjugate x y f w = (w : TwoSphere) := by
  have hn := norm_pos_iff.mpr (tangent_ne x 0)
  have hp := (div_pos hn hr).trans_le hw
  have hn' := norm_pos_iff.mp hp
  have hk : ‖center x 0 + tangent x 0/w - center x 0‖ ≤ r := by
    rw [add_sub_cancel_left,norm_div,div_le_iff₀ hp,mul_comm]
    exact (div_le_iff₀ hr).mp hw
  rw [conjugate_apply,chart_symm_nonzero x hn',hf _ hk]
  apply (chart y).eq_symm_apply.mp
  rw [chart,window_symm_finite _ hn',germ,add_sub_cancel_left,
    ← mul_div_assoc,div_mul_cancel₀ _ (tangent_ne x 0)]

variable {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S]
  {v : S → Ordered (m+1)} {F : S → Ambient}

theorem continuous_conjugate (hs : Continuous v) (h : Track x v F) :
    Continuous fun q : S × TwoSphere => conjugate x (v q.1) (F q.1) q.2 :=
  (continuous_chart hs).comp (continuous_fst.prodMk (h.continuous.comp
    (continuous_fst.prodMk ((chart x).continuous_symm.comp continuous_snd))))

def normalized (hs : Continuous v) (h : Track x v F) : PlaneFamily S :=
  restrictFamily (fun s => conjugate x (v s) (F s))
    (fun s => conjugate_infty (h.at_time s)) (continuous_conjugate hs h) (by
      obtain ⟨r,hr,k⟩ := h.uniform 0
      exact ⟨_,div_pos (norm_pos_iff.mpr (tangent_ne x 0)) hr,fun s => conjugate_far hr (k s)⟩)

theorem normalized_eq (hs : Continuous v) (h : Track x v F) (s : S) (w : ℂ) :
    ((normalized hs h).move s w : TwoSphere) = conjugate x (v s) (F s) w :=
  finitePart_eq _ (conjugate_infty (h.at_time s)) w

theorem normalized_mark (hs : Continuous v) (h : Track x v F) (s : S) (i : Fin m) :
    (normalized hs h).move s (point x i) = point (v s) i :=
  OnePoint.coe_injective ((normalized_eq hs h s _).trans (conjugate_mark (h.at_time s) i))

theorem normalized_id (hs : Continuous v) (h : Track x v F)
    {s : S} (hv : v s = x) (hf : F s = 1) (w : ℂ) : (normalized hs h).move s w = w := by
  apply OnePoint.coe_injective
  rw [normalized_eq,hv,hf,conjugate_refl,Homeomorph.one_apply]

theorem normalized_sphere (hs : Continuous v) (h : Track x v F) (s : S) :
    (normalized hs h).sphere s = conjugate x (v s) (F s) := by
  apply Homeomorph.ext
  intro w
  cases w using OnePoint.rec with
  | infty => exact (conjugate_infty (h.at_time s)).symm
  | coe w => exact normalized_eq hs h s w

end Punctured

end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
