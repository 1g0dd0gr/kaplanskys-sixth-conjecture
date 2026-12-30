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

public import LeanK6.Rigidity.TangentDirections.FlowLog
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated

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

open Metric

theorem compact_perturbation {f : ℂ → ℂ} (c : Continuous f)
    (R : ℝ) (e : ∀ z : ℂ, R < ‖z‖ → f z = z) : IsProperMap f := by
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨c,fun K hK => ((isCompact_closedBall 0 R).union hK).of_isClosed_subset
    (hK.isClosed.preimage c) ?_⟩
  intro z hz
  rcases le_or_gt ‖z‖ R with d|d
  · exact Or.inl (by simpa [mem_closedBall] using d)
  exact Or.inr (e z d ▸ (show f z ∈ K from hz))

theorem global_inverse {f : ℂ → ℂ} (d : PlaneRegular f)
    (R : ℝ) (e : ∀ z : ℂ, R < ‖z‖ → f z = z) :
    ∃ g : ℂ ≃ₜ ℂ, (g : ℂ → ℂ) = f := by
  have h : IsLocalHomeomorph f := by
    intro z
    let A := (LinearEquiv.ofInjectiveEndo
      (fderiv ℝ f z).toLinearMap (d.nonsingular z)).toContinuousLinearEquiv
    have a : HasFDerivAt f (A : ℂ →L[ℝ] ℂ) z := (d.differentiable z).hasFDerivAt
    exact ⟨_,d.smooth.contDiffAt.mem_toOpenPartialHomeomorph_source a (by simp),
      d.smooth.contDiffAt.toOpenPartialHomeomorph_coe a (by simp)⟩
  have p := compact_perturbation d.smooth.continuous R e
  have cov : IsCoveringMap f := by
    rw [isCoveringMap_iff_isCoveringMapOn_univ]
    apply p.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn _
      (fun z _ => h z)
    intro x _
    exact (p.isCompact_preimage (isCompact_singleton (x := x))).finite
      (.of_openPartialHomeomorph f subset_rfl fun z _ => by
        obtain ⟨u,a,b⟩ := h z
        exact ⟨u,a,b.symm⟩)
  obtain ⟨g,⟨h₀,he⟩,_⟩ := cov.existsUnique_continuousMap_lifts
    (ContinuousMap.id _) (f 0) 0 rfl
  have u := cov.eq_of_comp_eq (g.continuous.comp d.smooth.continuous)
    continuous_id (funext fun z => congrFun he (f z)) 0 h₀
  exact ⟨⟨⟨f,g,congrFun u,congrFun he⟩,d.smooth.continuous,g.continuous⟩,rfl⟩

end PlaneFlow

end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
