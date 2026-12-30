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

public import LeanK6.Rigidity.TangentDirections.FlowAngle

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

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def liftApp₀ : C(I, E →L[ℝ] F) →ₗ[ℝ] C(I,E) →ₗ[ℝ] C(I,F) where
  toFun A := {
    toFun v := ⟨fun t => A t (v t), A.continuous.clm_apply v.continuous⟩
    map_add' _ _ := ContinuousMap.ext fun t => (A t).map_add _ _
    map_smul' _ _ := ContinuousMap.ext fun t => (A t).map_smul _ _ }
  map_add' _ _ := LinearMap.ext fun _ => ContinuousMap.ext fun _ => rfl
  map_smul' _ _ := LinearMap.ext fun _ => ContinuousMap.ext fun _ => rfl

def liftApp : C(I, E →L[ℝ] F) →L[ℝ] C(I,E) →L[ℝ] C(I,F) :=
  (liftApp₀ (E := E) (F := F)).mkContinuous₂
    (E := C(I,E →L[ℝ] F)) (F := C(I,E)) (G := C(I,F))
    (σ₁₃ := RingHom.id ℝ) (σ₂₃ := RingHom.id ℝ) 1 fun A v => by
    rw [one_mul,ContinuousMap.norm_le _ (by positivity)]
    intro t
    exact ((A t).le_opNorm _).trans
      (mul_le_mul (A.norm_coe_le_norm t) (v.norm_coe_le_norm t) (norm_nonneg (v t)) (norm_nonneg A))

def superpose (f : E → F) (hf : Continuous f) : C(I,E) → C(I,F) :=
  fun x => (⟨f,hf⟩ : C(E,F)).comp x

theorem superpose_deriv {f : E → F} (hf : ContDiff ℝ ∞ f) (u : C(I,E)) :
    HasFDerivAt (superpose f hf.continuous)
      (liftApp (superpose (fderiv ℝ f) (hf.continuous_fderiv (by simp)) u)) u := by
  let G : E → C(I,E →L[ℝ] F) := fun x =>
    ⟨fun t => fderiv ℝ f (u t+x),
      (hf.continuous_fderiv (by simp)).comp (u.continuous.add continuous_const)⟩
  have c : Continuous G := ContinuousMap.continuous_of_continuous_uncurry _
    ((hf.continuous_fderiv (by simp)).comp ((u.continuous.comp continuous_snd).add continuous_fst))
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨r,hr,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (c.continuousAt.preimage_mem_nhds (closedBall_mem_nhds (G 0) hε))
  filter_upwards [closedBall_mem_nhds u hr] with v hv
  apply (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg _))).mpr
  intro t
  have d (z : E) (hz : z ∈ closedBall (u t) r) : ‖fderiv ℝ f z - fderiv ℝ f (u t)‖ ≤ ε := by
    have h₀ : z-u t ∈ closedBall (0:E) r := by simpa [mem_closedBall,dist_eq_norm] using hz
    have h₁ : G (z-u t) ∈ closedBall (G 0) ε := h h₀
    rw [mem_closedBall] at h₁
    have h₁ : ‖G (z-u t)-G 0‖ ≤ ε := (dist_eq_norm (G (z-u t)) (G 0)).symm.trans_le h₁
    have e := ((G (z-u t)-G 0).norm_coe_le_norm t).trans h₁
    simpa [G] using e
  have h₁ := (v-u).norm_coe_le_norm t
  rw [mem_closedBall,dist_eq_norm] at hv
  have h₂ : v t ∈ closedBall (u t) r := by rw [mem_closedBall,dist_eq_norm]; exact h₁.trans hv
  exact ((convex_closedBall _ _).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun z _ => (hf.differentiable (by simp) z).hasFDerivAt.hasFDerivWithinAt)
    d (mem_closedBall_self hr.le) h₂).trans (mul_le_mul_of_nonneg_left h₁ hε.le)

theorem superpose_smooth {f : E → F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (superpose f hf.continuous) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing F with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact ContinuousMap.continuous_of_continuous_uncurry _ (hf.continuous.comp
      (continuous_fst.eval continuous_snd))
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun u => (superpose_deriv hf u).differentiableAt, fun h => by simp at h, ?_⟩
    rw [show fderiv ℝ (superpose f hf.continuous) = fun u =>
      liftApp (superpose (fderiv ℝ f) (hf.continuous_fderiv (by simp)) u) from
      funext fun u => (superpose_deriv hf u).fderiv]
    exact (ContinuousLinearMap.contDiff (E := C(I,E →L[ℝ] F))
      (F := C(I,E) →L[ℝ] C(I,F)) liftApp).comp (ih (hf.fderiv_right (by simp)))

end PlaneFlow

end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
