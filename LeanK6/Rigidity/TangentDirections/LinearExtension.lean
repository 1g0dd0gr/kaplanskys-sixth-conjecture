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

public import LeanK6.Rigidity.TangentDirections.LinearSteps
public import LeanK6.Rigidity.TangentDirections.FlatExtension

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

open Local

def constantPlane : PlaneFamily I where
  move _ := id
  continuous := continuous_snd
  bijective _ := Function.bijective_id
  support := ⟨1,one_pos,fun _ _ _ => rfl⟩

theorem extend_linear {a : I → ℂ} (ha : Continuous a) (hp : ∀ t, 0 < (a t).re)
    (p : ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ F : PlaneFamily I, Extension p ρ (fun t => axis (a t)) F ∧
      (∀ t, a t = 1 → ∀ z, F.move t z = z) ∧ ∀ t, PlaneRegular (F.move t) := by
  obtain ⟨n,hn⟩ := small_steps ha hp
  let w (j : ℕ) (t : I) := segment (a t) (cut n j)
  have hc (j : ℕ) : Continuous (w j) := segment_continuous ha continuous_const
  have hw (j : ℕ) (t : I) : 0 < (w j t).re := segment_pos (hp t) _
  have e (j : ℕ) (hj : j ≤ n+1) :
      ∃ F : PlaneFamily I, Extension p ρ (fun t => axis (w j t)) F ∧
        (∀ t, a t = 1 → ∀ z, F.move t z = z) ∧ ∀ t, PlaneRegular (F.move t) := by
    induction j with
    | zero =>
      refine ⟨constantPlane,⟨fun _ _ _ => rfl,fun s => ?_⟩,fun _ _ _ => rfl,
        fun _ => PlaneRegular.id_regular⟩
      exact Eventually.of_forall fun q => by simp [constantPlane,w,cut_start,segment_zero,axis_one]
    | succ j ih =>
      obtain ⟨F,kF,sF,rF⟩ := ih (Nat.le_of_succ_le hj)
      have hu := Nat.le_of_succ_le_succ hj
      obtain ⟨G,kG,sG,rG⟩ := linear_step
        (increment_continuous (hc j) (hc (j+1)) (hw j)) (hn j hu) p hρ
      refine ⟨G.comp F,?_,fun t ht z => ?_,fun t => (rG t).comp (rF t)⟩
      · have k := kG.comp kF (fun t => map_zero _)
        have q : (fun t d => axis (w j t) d + (axis (w j t) d).re • increment
            (w j t) (w (j+1) t)) = fun t => (axis (w (j+1) t) : ℂ → ℂ) :=
          funext fun t => funext fun d => axis_step (hw j t) _ d
        rw [←q]
        exact k
      have e : increment (w j t) (w (j+1) t) = 0 := by
        simp only [w,ht,segment_static,increment_self]
      exact (sG t e _).trans (sF t ht z)
  obtain ⟨F,kF,sF,rF⟩ := e (n+1) le_rfl
  exact ⟨F,by simpa only [w,cut_end,segment_end] using kF,sF,rF⟩

theorem Family.extend {u : LocalFamily} (h : Family u) (p : ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ F : PlaneFamily I, Extension p ρ u F ∧
      StaticEnds u F ∧ (SmoothNear u → ∀ t, PlaneRegular (F.move t)) := by
  obtain ⟨F,kF,sF,rF⟩ := h.extend_remainder p hρ
  obtain ⟨G,kG,sG,rG⟩ := extend_linear h.columns h.column_pos p hρ
  refine ⟨G.comp F,?_,fun t ht he z => ?_,fun hs t => (rG t).comp (rF hs t)⟩
  · have e := kG.comp kF (fun t => by rw [h.origin_remainder,add_zero])
    have q : (fun t z => axis (column u t) (z + remainder u t z)) = u :=
      funext fun t => funext (h.normalized t)
    exact q ▸ (show Extension p ρ (fun t z => axis (column u t) (z + remainder u t z))
      (G.comp F) from e)
  exact (sG t he.column_eq _).trans (sF t ht he z)

end Tangent

end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
