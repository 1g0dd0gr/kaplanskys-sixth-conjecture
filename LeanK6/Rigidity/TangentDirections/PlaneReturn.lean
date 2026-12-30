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

public import LeanK6.Rigidity.TangentDirections.PlaneSlide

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

namespace Slide

variable {m : ℕ} {H : PlaneFamily I} {x : Ordered m} {V : Fin m → I × I → ℂ}
  (w : ℂ) (h : ∀ i, Secants H.move (center x i) (tangent x i) (V i))

def loop (w : ℂ) (h : ∀ i, Secants H.move (center x i) (tangent x i) (V i)) :
    C(I × I,Ordered m) where
  toFun q :=
    (⟨fun i => H.move q.1 (center x i + offset w q.2) - offset w q.2,by
      intro i j e
      exact x.1.property (add_right_cancel ((H.bijective q.1).1 (sub_left_inj.mp e)))⟩,
      fun i => ⟨_,ne w (h i) (tangent_ne x i) q⟩)
  continuous_toFun := by
    refine ((continuous_pi fun i => ?_).subtype_mk _).prodMk
      (continuous_pi fun i => (continuous w (h i)).subtype_mk _)
    exact (H.continuous.comp (continuous_fst.prodMk (continuous_const.add
      ((offset_continuous _).comp continuous_snd)))).sub ((offset_continuous _).comp continuous_snd)

theorem initial_points (t : I) (i : Fin m) :
    center (loop w h (t,0)) i = H.move t (center x i) := by
  change H.move t (center x i + offset w 0) - offset w 0 = _
  simp

theorem initial_vectors (t : I) (i : Fin m) : tangent (loop w h (t,0)) i = V i (t,0) :=
  ite_eq_left rfl

theorem static_loop (t : I) (e : H.move t = id) (s : I) : loop w h (t,s) = x := by
  refine Prod.ext (Subtype.ext (funext fun i => ?_)) (funext fun i => Subtype.ext
    (static w (h i) e s))
  change H.move t (center x i + offset w s) - offset w s = center x i
  rw [e,id_eq,add_sub_cancel_right]

theorem far : ∃ w : ℂ, ∀ t, loop w h (t,1) = x := by
  obtain ⟨R,hr,e⟩ := H.support
  obtain ⟨B,_,hb⟩ := Local.radius (ContinuousMap.const Unit x)
  let U : C(Fin m,ℂ) := ⟨tangent x,continuous_of_discreteTopology⟩
  let w : ℂ := (R+B+‖U‖:ℝ)
  have hw : R+B+‖U‖ ≤ ‖w‖ := by
    rw [show w = _ from rfl,Complex.norm_real,Real.norm_eq_abs]
    exact le_abs_self _
  have hw' (i : Fin m) : R+‖U‖ ≤ ‖center x i+w‖ := by
    have hm := norm_sub_le (center x i+w) (center x i)
    rw [add_sub_cancel_left] at hm
    have hB : ‖center x i‖ ≤ B := hb () i
    linarith
  have h₁ (t : I) (i : Fin m) : H.move t (center x i+w) = center x i+w :=
    e t _ (by linarith [hw' i,norm_nonneg U])
  have h₂ (t : I) (i : Fin m) :
      H.move t (center x i+w+tangent x i) = center x i+w+tangent x i := by
    have hm := norm_sub_le (center x i+w+tangent x i) (tangent x i)
    rw [add_sub_cancel_right] at hm
    have d : ‖tangent x i‖ ≤ ‖U‖ := U.norm_coe_le_norm i
    exact e t _ (by linarith [hw' i])
  refine ⟨w,fun t => Prod.ext (Subtype.ext (funext fun i => ?_))
    (funext fun i => Subtype.ext (at_end w t (h₁ t i) (h₂ t i)))⟩
  change H.move t (center x i + offset w 1) - offset w 1 = center x i
  rw [offset_one,h₁,add_sub_cancel_right]

end Slide

end PlaneFlow

end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
