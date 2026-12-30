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

public import LeanK6.Rigidity.TangentDirections.PlaneLift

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

namespace Smooth

open Punctured Tangent PlaneFlow

variable {m : ℕ} {x : Ordered (m+1)}

theorem chart_push (x : Ordered (m+1)) (i : Fin m) :
    Pushes (center x i.succ) (point x i) (tangent x i.succ) (needle x i) (chart x) := by
  let u (z : ℂ) := tangent x 0 / (displacement x i + z) - point x i
  have c : Coordinates (center x i.succ) (point x i) (chart x) u := by
    refine ⟨by simp [u,point],?_⟩
    have e : center x i.succ + 0 ≠ center x 0 := by
      rw [add_zero]
      exact Function.Injective.ne x.1.property (Fin.succ_ne_zero _)
    filter_upwards [((continuous_const.add continuous_id).continuousAt (x := (0:ℂ))).eventually_ne e]
      with z hz
    change center x i.succ + z ≠ center x 0 at hz
    rw [chart,window_finite _ hz]
    apply congrArg OnePoint.some
    unfold u
    rw [add_sub_cancel]
    congr 1
    unfold displacement
    abel
  have d : HasDerivAt u (-(tangent x 0) / displacement x i ^ 2) 0 := by
    have a := ((hasDerivAt_const (0:ℂ) (tangent x 0)).div
      ((hasDerivAt_id' (0:ℂ)).const_add (displacement x i)) (by simp [displacement_ne])).sub_const
      (point x i)
    simpa [u,displacement_ne] using a
  refine ⟨u,c,_,d.hasFDerivAt.restrictScalars ℝ,?_⟩
  change tangent x i.succ * (-(tangent x 0) / displacement x i ^ 2) = _
  rw [needle,←mul_div_assoc,mul_comm]

theorem lift_normalized {F : I → Ambient} (h : Track x (fun _ => x) F)
    (e : F 0 = 1) (d : Diffeo (F 1)) :
    ∃ A, Lift (puncture m x) A ∧ A 1 = (conjugate x x (F 1))⁻¹ := by
  let H := Punctured.normalized continuous_const h
  have k : H.sphere 1 = conjugate x x (F 1) := Punctured.normalized_sphere continuous_const h _
  have a : Diffeo (H.sphere 1) := by
    rw [k]
    exact ((chart_diffeo x).comp d).comp (chart_diffeo x).inv
  have b : H.sphere 0 = 1 := by
    rw [show H.sphere 0 = conjugate x x (F 0) from Punctured.normalized_sphere continuous_const h _,
      e,conjugate_refl]
  rw [←k]
  apply lift_inverse H a b
  intro i
  apply arc_of_family Family.identity (tangent_ne (puncture m x) i)
  · intro t; rw [fderiv_id]; rfl
  intro t
  filter_upwards [normalized_near continuous_const h i t] with q hq
  rw [center_puncture]
  simpa only [div_self (needle_ne _ _),bend_self,zero_mul,add_zero,div_one,one_mul,id_eq]
    using hq

def unwrap (x : Ordered (m+1)) (f : Ambient) : Ambient := (chart x)⁻¹ * f * chart x

theorem unwrap_push {A : I → Ambient} (h : Lift (puncture m x) A) (t : I)
    (i : Fin (m+1)) :
    Pushes (center x i) (center x i) (tangent x i) (tangent x i) (unwrap x (A t)) := by
  cases i using Fin.cases with
  | zero =>
    apply Pushes.local_identity
    have e : Tendsto (chart x) (𝓝 ((center x 0 : ℂ):TwoSphere)) (𝓝 OnePoint.infty) := by
      rw [←chart_first x]; exact (chart x).continuous.continuousAt.tendsto
    filter_upwards [e.eventually (h.far t)] with q hq
    change (chart x).symm (A t (chart x q)) = q
    rw [hq,Homeomorph.symm_apply_apply]
  | succ i =>
    exact (((chart_push x i).inverse (chart_diffeo x)).comp (h.pushes t i)).comp (chart_push x i)

theorem affine_lift {n : ℕ} {z : Ordered n} {f : Ambient} (hn : 0 < n) (d : Diffeo f)
    (h : Relative z z f 1) :
    ∃ A : I → Ambient, Joint A ∧ (∀ t, Diffeo (A t)) ∧ A 0 = 1 ∧ A 1 = f ∧
      ∀ t i, Pushes (center z i) (center z i) (tangent z i) (tangent z i) (A t) := by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨F,h₀,h₁,k⟩ := h
    have a := k.at_time 0
    rw [h₀] at a
    have g := k.before a.inverse
    obtain ⟨A,b,e⟩ := lift_normalized g (by rw [h₀,mul_inv_cancel]) (by
      rw [h₁,one_mul]; exact d.inv)
    have j := chart_diffeo z
    refine ⟨fun t => unwrap z (A t),
      ((Joint.constant j.backward).comp b.joint).comp (Joint.constant j.forward),
      fun t => (j.inv.comp (b.diffeo t)).comp j,?_,?_,unwrap_push b⟩
    · change unwrap z (A 0) = 1
      rw [b.zero,unwrap,mul_one,inv_mul_cancel]
    change unwrap z (A 1) = f
    rw [e,h₁,one_mul,unwrap,conjugate]
    group

end Smooth

end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
