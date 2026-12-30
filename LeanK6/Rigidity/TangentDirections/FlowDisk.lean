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

public import LeanK6.Rigidity.TangentDirections.FlowCap
public import LeanK6.Rigidity.TangentDirections.FlowProper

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
open Set
open scoped Classical unitInterval ContDiff

namespace FramedMotion
open Topology Filter

namespace PlaneFlow

structure SmoothPlane (F : ℝ → ℂ → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ (fun q : ℝ × ℂ => F q.1 q.2)
  regular : ∀ t, PlaneRegular (F t)
  support : ∃ R > (0:ℝ), ∀ t z, R ≤ ‖z‖ → F t z = z

theorem SmoothPlane.bijective {F : ℝ → ℂ → ℂ} (h : SmoothPlane F) (t : ℝ) :
    Function.Bijective (F t) := by
  obtain ⟨R,_,e⟩ := h.support
  obtain ⟨f,k⟩ := global_inverse (h.regular t) R (fun z hz => e _ _ hz.le)
  exact k ▸ f.bijective

theorem Disk.smooth_isotopy {f : ℂ ≃ₜ ℂ} {R : ℝ} (h : Disk f R) :
    ∃ F : ℝ → ℂ → ℂ, SmoothPlane F ∧ (∀ z, F 0 z = z) ∧ (∀ z, F 1 z = f z) := by
  obtain ⟨X,⟨u⟩⟩ := h.field
  obtain ⟨B,k⟩ := u.exists_band
  obtain ⟨M,hM,hb⟩ := k.bounded
  obtain ⟨C,a,ha⟩ := make_fall M (B+1) hM
  obtain ⟨D,b,hd⟩ := make_fall M (C+1) hM
  have g : Cap f R B M C D u.sheet a b := ⟨k,hb,ha,hd⟩
  let F t := close u.sheet a b (Real.smoothTransition t)
  refine ⟨F,⟨g.smooth.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk
    contDiff_snd),fun t => g.regular _ ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩,
    ⟨D+R+1,by linarith [ha.lt,hd.lt,h.positive,k.edge],fun t z hz => g.supp _ z (by linarith)⟩⟩,
    fun z => ?_,fun z => ?_⟩
  · simp [F,g.first]
  simp [F,g.last]

end PlaneFlow

end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
