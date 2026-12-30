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
public import LeanK6.Moduli.RootStacks.Metrics.Walk
public import LeanK6.Moduli.MarkedSpheres.Dimension
public import LeanK6.Moduli.MarkedSpheres.TangentEquivalence

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 9500
set_option synthInstance.maxHeartbeats 135000

namespace LeanK6.Divisibility.RootMetric
open Filter Topology Metric
open scoped Classical ContDiff
attribute [local instance] InnerProductSpace.complexToReal

open Algebraic

variable {A : Presentation} (d : ClosedHermitianForm A) (x : A.Obj)

def parameter : A.V → A.V := fun z =>
  (d.c (A.point x)).coord (A.point (d.normal.c x z)).val

theorem parameter_zero : parameter d x 0 = 0 := by
  rw [parameter,d.normal.centre]
  exact (d.c _).coord_centre

theorem parameter_hol : ContDiffAt ℂ ∞ (parameter d x) 0 := by
  refine ContDiffAt.comp (f:=fun z => (A.point (d.normal.c x z)).val)
    (g:=(d.c (A.point x)).coord) 0 ?_ (d.analytic.forward x)
  rw [d.normal.centre]
  exact (d.c _).coord_smooth _ (d.c _).target

theorem parameter_near : ∀ᶠ z in 𝓝 (0 : A.V),
    parameter d x z ∈ (d.c (A.point x)).e.source ∧
    (d.c (A.point x)).e (parameter d x z) = A.point (d.normal.c x z) := by
  let u := d.c (A.point x)
  have v := A.point.continuous.continuousAt.comp (d.normal.c x).continuous.continuousAt (x:=0)
  have w := v.tendsto
  simp only [Function.comp_apply,d.normal.centre] at w
  filter_upwards [w (u.e.open_target.mem_nhds u.target)] with z hz
  have h := u.e.map_target hz
  rw [u.coord_eq _ hz] at h
  exact ⟨h,u.recover hz⟩

theorem parameter_surj : Function.Surjective (fderiv ℂ (parameter d x) 0) := by
  obtain ⟨f,hf,h0,he⟩ := d.analytic.inverse x
  let u := d.c (A.point x)
  let b : A.V → A.V := fun z => f (u.e z).val
  have hb : ContDiffAt ℂ ∞ b 0 := ContDiffAt.comp 0 (by rw [u.centre]; exact hf)
    (u.analytic u.source)
  have b0 : b 0 = 0 := by simp only [b,u.centre,h0]
  have cp : Tendsto (A.point.symm ∘ u.e) (𝓝 0) (𝓝 x) := by
    have t := (A.point.symm.continuous.continuousAt.comp (u.e.continuousAt u.source)).tendsto
    simpa only [Function.comp_apply,u.centre,Homeomorph.symm_apply_apply] using t
  have e : parameter d x ∘ b =ᶠ[𝓝 0] id := by
    filter_upwards [cp.eventually he,u.e.open_source.mem_nhds u.source] with z hz hm
    simp only [Function.comp_apply,Homeomorph.apply_symm_apply] at hz
    change u.coord (A.point (d.normal.c x (f (u.e z).val))).val = z
    rw [hz,Homeomorph.apply_symm_apply]
    exact u.inverse hm
  have a := (parameter_hol d x).differentiableAt (by simp)
  have b' := hb.differentiableAt (by simp)
  have t := e.fderiv_eq (𝕜:=ℂ)
  rw [fderiv_comp _ (by rw [b0]; exact a) b',b0,fderiv_id] at t
  exact fun v => ⟨fderiv ℂ b 0 v,DFunLike.congr_fun t v⟩

end LeanK6.Divisibility.RootMetric
end
