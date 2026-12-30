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

public import LeanK6.Rigidity.TangentDirections.PlaneVariation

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

open Local

variable {m : ℕ} {x y z : Ordered m} {u v : ℂ → ℂ}

structure Frames (x y : Ordered m) (u : ℂ → ℂ) : Prop where
  points : ∀ i, u (center x i) = center y i
  vectors : ∀ i, fderiv ℝ u (center x i) (tangent x i) = tangent y i

namespace Frames

theorem identity (x : Ordered m) : Frames x x id :=
  ⟨fun _ => rfl,fun i => by rw [fderiv_id]; rfl⟩

theorem comp (a : Frames y z u) (b : Frames x y v) (hu : Differentiable ℝ u)
    (hv : Differentiable ℝ v) : Frames x z (u ∘ v) := by
  refine ⟨fun i => by rw [Function.comp_apply,b.points,a.points],fun i => ?_⟩
  rw [fderiv_comp _ (hu _) (hv _),ContinuousLinearMap.comp_apply,b.points,b.vectors,a.vectors]

theorem affine (a : ∀ i, u =ᶠ[𝓝 (center x i)] germ x y i) : Frames x y u := by
  refine ⟨fun i => (a i).self_of_nhds.trans (germ_center _ _ _),fun i => ?_⟩
  rw [(a i).fderiv_eq,((germ_deriv _ _ _ _).hasFDerivAt.restrictScalars ℝ).fderiv]
  change tangent x i * (tangent y i / tangent x i) = _
  exact mul_div_cancel₀ _ (tangent_ne x i)

end Frames

structure Run (A : I → ℂ → ℂ) : Prop where
  spatial : Spatial A
  regular : ∀ t, PlaneRegular (A t)
  support : ∃ R > (0:ℝ), ∀ t w, R ≤ ‖w‖ → A t w = w

theorem Run.comp {A B : I → ℂ → ℂ} (h : Run A) (k : Run B) :
    Run (fun t => A t ∘ B t) := by
  obtain ⟨R,hr,e⟩ := h.support
  obtain ⟨S,_,d⟩ := k.support
  refine ⟨h.spatial.comp k.spatial,fun t => (h.regular t).comp (k.regular t),
    max R S,lt_max_of_lt_left hr,fun t w hw => ?_⟩
  rw [Function.comp_apply,d _ _ (max_le_iff.mp hw).2,e _ _ (max_le_iff.mp hw).1]

theorem SmoothPlane.run {F : ℝ → ℂ → ℂ} (h : SmoothPlane F) : Run h.family.move :=
  ⟨h.spatial,fun t => h.regular t,h.family.support⟩

theorem carry (p : C(I × I,Ordered m)) :
    ∃ A : I → ℂ → ℂ, Run A ∧ (∀ t, Frames (p (t,0)) (p (t,1)) (A t)) ∧
      ∀ t, (∀ s, p (t,s) = p (t,0)) → A t = id := by
  obtain ⟨r,hr,hs⟩ := separation p
  obtain ⟨R,hR,hb⟩ := radius p
  obtain ⟨B,hB,hc⟩ := ratio_bound p
  obtain ⟨δ,hδ,hd⟩ := uniform_cost p r
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hδ
  let A (t : I) := walk p r n (n+1) (t,1)
  refine ⟨A,⟨(Spatial.stages _ _ _ _).pull (continuous_id.prodMk continuous_const),
    fun t => walk_regular p r n (fun s t h => hd _ _ (h.trans_lt hn)) le_rfl (t,1),
    R+2*r,by positivity,fun t _ => walk_fixed p r n hr hb _ (t,1)⟩,?_,?_⟩
  · intro t
    refine Frames.affine (fun i => ?_)
    filter_upwards [Metric.closedBall_mem_nhds (center (p (t,0)) i) (div_pos hr hB)] with w hw
    rw [Metric.mem_closedBall,dist_eq_norm] at hw
    unfold A
    rw [walk_germ p r n hr hs hB hc _ (t,1) i hw,stage,cut_end,mul_one]
  intro t h
  exact funext fun w => walk_static p r n (n+1) (t,1)
    (fun i => (h _).trans (h _).symm) w

end PlaneFlow

end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
