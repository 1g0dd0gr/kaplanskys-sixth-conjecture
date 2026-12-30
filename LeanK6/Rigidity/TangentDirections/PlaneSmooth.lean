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

public import LeanK6.Rigidity.TangentDirections.PlaneConnect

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

open Metric Local

namespace Run

variable {A : I → ℂ → ℂ} (h : Run A)
include h

theorem mesh :
    ∃ δ > (0:ℝ), ∀ s t : I, dist s t < δ →
      ∀ v : I, ∀ z, Function.Injective (fderiv ℝ (mix v (A s) (A t)) z) := by
  let Q := (I × I) × I × ℂ
  let D (q : Q) := fderiv ℝ (mix q.2.1 (A q.1.1) (A q.1.2)) q.2.2
  have cx : Continuous (fun q : Q => fderiv ℝ (A q.1.1) q.2.2) := h.spatial.deriv.comp
    ((continuous_fst.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd))
  have cy : Continuous (fun q : Q => fderiv ℝ (A q.1.2) q.2.2) := h.spatial.deriv.comp
    ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd))
  have cv : Continuous (fun q : Q => (q.2.1 : ℝ)) :=
    (continuous_fst.comp continuous_snd).subtypeVal
  have c : Continuous D := (cx.add (cv.smul (cy.sub cx))).congr fun q =>
    (mix_differential q.2.1 (h.spatial.diff _ _) (h.spatial.diff _ _)).symm
  obtain ⟨R,hr,e⟩ := h.support
  let K : Set Q := (univ ×ˢ univ ×ˢ closedBall (0:ℂ) R) ∩
    {q | ¬ Function.Injective (D q)}
  have k : IsCompact K :=
    (isCompact_univ.prod (isCompact_univ.prod (isCompact_closedBall _ _))).inter_right
      (ContinuousLinearMap.isOpen_injective.preimage c).isClosed_compl
  let size (q : Q) := dist q.1.1 q.1.2
  have b : Continuous size := (continuous_fst.comp continuous_fst).dist
    (continuous_snd.comp continuous_fst)
  have u : ∃ δ > (0:ℝ), ∀ q ∈ K, δ ≤ size q := by
    rcases K.eq_empty_or_nonempty with m|m
    · exact ⟨1,one_pos,by simp [m]⟩
    obtain ⟨⟨⟨s,t⟩,v,z⟩,⟨_,n⟩,l⟩ := k.exists_isMinOn m b.continuousOn
    refine ⟨_,dist_pos.mpr (show s ≠ t from ?_),fun q hq => l hq⟩
    intro E
    subst t
    have d : mix v (A s) (A s) = A s := by funext w; simp [mix]
    apply n
    change Function.Injective (fderiv ℝ (mix v (A s) (A s)) z)
    rw [d]
    exact (h.regular s).nonsingular z
  obtain ⟨δ,hδ,uδ⟩ := u
  refine ⟨δ,hδ,fun s t d v z => ?_⟩
  rcases le_or_gt ‖z‖ R with hz|hz
  · by_contra n
    exact d.not_ge (uδ ((s,t),v,z) ⟨⟨mem_univ _,mem_univ _,by
      simpa [mem_closedBall] using hz⟩,n⟩)
  have a : mix v (A s) (A t) =ᶠ[𝓝 z] id := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hz)] with w hw
    simp [mix,e s w hw.le,e t w hw.le]
  rw [a.fderiv_eq,fderiv_id]
  exact Function.injective_id

theorem smooth_connect {m : ℕ} {x : Ordered m} (fix : ∀ t, Frames x x (A t)) :
    Connect x (A 0) (A 1) := by
  obtain ⟨δ,hδ,d⟩ := h.mesh
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hδ
  obtain ⟨R,hr,e⟩ := h.support
  have u (j : ℕ) (hj : j ≤ n+1) : Connect x (A 0) (A (cut n j)) := by
    induction j with
    | zero =>
      rw [cut_start]
      exact Connect.refl (h.regular _) (fix _) R hr (e _)
    | succ j ih =>
      have m := cut_dist n j (by omega) 1
      rw [one_mul,one_mul] at m
      exact (ih (by omega)).trans (mix_connect (h.regular _) (h.regular _)
        (fix _) (fix _) hr (e _) (e _) (d _ _ (m.trans_lt hn)))
  simpa only [cut_end] using u (n+1) le_rfl

end Run

end PlaneFlow

end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
