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

public import LeanK6.Rigidity.TangentDirections.FlowSmooth
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import LeanK6.Rigidity.Cohomology.Sphere.PointShift
public import LeanK6.Rigidity.Cohomology.Sphere.SNCRigid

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

theorem smooth_log {W L : ℂ → ℂ} (s : ContDiff ℝ ∞ W)
    (c : Continuous L) (e : ∀ z, Complex.exp (L z) = W z) : ContDiff ℝ ∞ L := by
  rw [contDiff_iff_contDiffAt]
  intro p
  let g (z : ℂ) := W z * Complex.exp (-L p)
  have eg (z) : g z = Complex.exp (L z-L p) := by
    rw [sub_eq_add_neg,Complex.exp_add,e]
  have a : g p ∈ Complex.slitPlane := by rw [eg,sub_self,Complex.exp_zero]; exact Complex.one_mem_slitPlane
  have b : ContDiff ℝ ∞ g := s.mul contDiff_const
  have d : ContDiffAt ℝ ∞ (fun z => L p + Complex.log (g z)) p :=
    contDiffAt_const.add (((Complex.contDiffAt_log a).restrict_scalars ℝ).fun_comp p b.contDiffAt)
  apply d.congr_of_eventuallyEq
  have h : Continuous (fun z => |(L z-L p).im|) := (c.sub continuous_const).im.abs
  filter_upwards [(h.continuousAt (x := p)).eventually
    (gt_mem_nhds (show |(L p-L p).im| < Real.pi by simp [Real.pi_pos]))] with z hz
  have k : |(L z-L p).im| < Real.pi := hz
  rw [eg,Complex.log_exp (abs_lt.mp k).1 (abs_lt.mp k).2.le,add_sub_cancel]

theorem compact_log {W : ℂ → ℂ} (s : ContDiff ℝ ∞ W) (n : ∀ z, W z ≠ 0)
    {R : ℝ} (hr : 0 < R) (e : ∀ z : ℂ, R < ‖z‖ → W z = 1) :
    ∃ L : ℂ → ℂ, ContDiff ℝ ∞ L ∧ (∀ z, Complex.exp (L z) = W z) ∧
      ∀ z : ℂ, R < ‖z‖ → L z = 0 := by
  let S := {z : ℂ | R < ‖z‖}
  have h : IsConnected S := by
    simpa [Rotate.exterior,S] using (Rotate.exterior_away 0 hr ∅ finite_empty).isConnected
  let _ : ConnectedSpace S := isConnected_iff_connectedSpace.mp h
  obtain ⟨p⟩ := (inferInstance : Nonempty S)
  have hp : Complex.exp 0 = W p := by rw [Complex.exp_zero,e _ p.property]
  obtain ⟨L,c,hL,l⟩ := log_lift s.continuous n _ hp
  have d := same_log (u := fun z : S => L z) (v := fun _ => 0)
    (c.comp continuous_subtypeVal) continuous_const p hL
    (fun z => (l z).trans ((e _ z.property).trans Complex.exp_zero.symm))
  exact ⟨L,smooth_log s c l,l,fun z hz => congrFun d ⟨z,hz⟩⟩

structure Disk (f : ℂ ≃ₜ ℂ) (R : ℝ) : Prop where
  positive : 0 < R
  smooth : PlaneRegular f
  away : ∀ z : ℂ, R < ‖z‖ → f z = z

namespace Disk

variable {f : ℂ ≃ₜ ℂ} {R : ℝ} (h : Disk f R)

include h in
theorem logarithm :
    ∃ L : ℂ → ℂ, ContDiff ℝ ∞ L ∧
      (∀ z, Complex.exp (L (f z)) = fderiv ℝ f z 1) ∧ ∀ z, R < ‖z‖ → L z = 0 := by
  let W (z : ℂ) := fderiv ℝ f (f.symm z) 1
  have s : ContDiff ℝ ∞ W :=
    ((h.smooth.smooth.fderiv_right (by simp)).comp (PlaneRegular.inverse f h.smooth)).clm_apply
      contDiff_const
  have n (z) : W z ≠ 0 := by
    intro e
    exact one_ne_zero (h.smooth.nonsingular _ (e.trans (map_zero _).symm))
  have e (z) (hz : R < ‖z‖) : W z = 1 := by
    have a : f.symm z = z := (f.symm_apply_eq).mpr (h.away z hz).symm
    have b : (f : ℂ → ℂ) =ᶠ[𝓝 z] id := by
      filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hz)] with y hy
      exact h.away _ hy
    unfold W
    rw [a,b.fderiv_eq,fderiv_id]
    rfl
  obtain ⟨L,c,l,d⟩ := compact_log s n h.positive e
  exact ⟨L,c,fun z => by simp [l,W],d⟩

end Disk

end PlaneFlow

end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
