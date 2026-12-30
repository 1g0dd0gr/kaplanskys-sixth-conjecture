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

public import LeanK6.Rigidity.Cohomology.Sphere.PuncturedMotion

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
open scoped Classical unitInterval

namespace FramedMotion

open Topology Filter

namespace Punctured

variable {m : ℕ}

def bend (x y : Ordered (m+1)) (i : Fin m) : ℂ :=
  1 / point x i - (needle y i / needle x i) / point y i

theorem bend_self (x : Ordered (m+1)) (i : Fin m) : bend x x i = 0 := by
  rw [bend,div_self (needle_ne _ _),sub_self]

theorem bend_cont (x : Ordered (m+1)) (i : Fin m) :
    Continuous (fun y => bend x y i) :=
  continuous_const.sub (((needle_cont i).div_const _).div (point_cont i) (fun _ => point_ne _ _))

def back (x : Ordered (m+1)) (i : Fin m) (d : ℂ) : ℂ :=
  center x 0 + tangent x 0 / (point x i + d)

theorem back_diff (x : Ordered (m+1)) (i : Fin m) {d : ℂ}
    (hd : point x i + d ≠ 0) :
    back x i d - center x i.succ = -(displacement x i * d) / (point x i + d) := by
  have he : displacement x i * point x i = tangent x 0 :=
    mul_div_cancel₀ _ (displacement_ne x i)
  rw [back]
  calc
    _ = tangent x 0 / (point x i + d) - displacement x i := by unfold displacement; ring
    _ = _ := by
      rw [div_sub' hd]
      congr 1
      rw [mul_comm _ (displacement x i),mul_add,he]
      ring

theorem back_zero (x : Ordered (m+1)) (i : Fin m) : back x i 0 = center x i.succ := by
  apply sub_eq_zero.mp
  rw [back_diff _ _ (by rw [add_zero]; exact point_ne _ _),mul_zero,neg_zero,zero_div]

theorem back_cont (x : Ordered (m+1)) (i : Fin m) : ContinuousAt (back x i) 0 :=
  continuousAt_const.add (continuousAt_const.div (continuousAt_const.add continuousAt_id)
    (by change point x i + 0 ≠ 0; rw [add_zero]; exact point_ne _ _))

theorem chain_coefficient (x y : Ordered (m+1)) (i : Fin m) :
    displacement y i * (point x i * bend x y i - 1) =
    -(tangent y i.succ / tangent x i.succ) * displacement x i := by
  unfold bend point needle
  field_simp [displacement_ne,tangent_ne]
  ring

theorem germ_back (x y : Ordered (m+1)) (i : Fin m) {d : ℂ}
    (hd : point x i + d ≠ 0) :
    germ x y i.succ (back x i d) - center y 0 =
      displacement y i * point x i * (1 + bend x y i * d) / (point x i + d) := by
  rw [germ,back_diff _ _ hd,eq_div_iff hd]
  calc
    _ = displacement y i * (point x i + d) +
        (-(tangent y i.succ / tangent x i.succ) * displacement x i) * d := by
      rw [add_sub_right_comm,add_mul,mul_assoc,div_mul_cancel₀ _ hd]
      unfold displacement
      ring
    _ = _ := by rw [← chain_coefficient]; ring

theorem fractional_back (x y : Ordered (m+1)) (i : Fin m) {d : ℂ}
    (hd : point x i + d ≠ 0) (hk : 1 + bend x y i * d ≠ 0) :
    chart y (germ x y i.succ (back x i d)) =
      (↑(point y i + (needle y i / needle x i) * (d / (1 + bend x y i * d))) :
        TwoSphere) := by
  have h₁ : germ x y i.succ (back x i d) ≠ center y 0 := by
    apply sub_ne_zero.mp
    rw [germ_back x y i hd]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (displacement_ne _ _) (point_ne _ _)) hk) hd
  rw [chart,window_finite _ h₁,germ_back x y i hd,OnePoint.coe_eq_coe]
  calc
    _ = point y i * (point x i + d) / (point x i * (1 + bend x y i * d)) := by
      rw [show point y i = tangent y 0 / displacement y i from rfl]
      field_simp [point_ne,displacement_ne,hk,hd]
    _ = _ := by
      rw [div_eq_iff (mul_ne_zero (point_ne _ _) hk),
        mul_comm (point x i) (1 + _),← mul_assoc,add_mul,mul_assoc _ (d / _) _,
        div_mul_cancel₀ _ hk]
      unfold bend
      field_simp [point_ne,needle_ne]
      ring

variable {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S]
  {x : Ordered (m+1)} {v : S → Ordered (m+1)} {F : S → Ambient}

theorem normalized_near (hs : Continuous v) (h : Track x v F) (i : Fin m) (s : S) :
    ∀ᶠ q : S × ℂ in 𝓝 (s,0),
      (normalized hs h).move q.1 (point x i + q.2) =
        point (v q.1) i + (needle (v q.1) i / needle x i) *
          (q.2 / (1 + bend x (v q.1) i * q.2)) := by
  let b (q : S × ℂ) := (q.1,back x i q.2)
  have he : Tendsto b (𝓝 (s,0)) (𝓝 (s,center x i.succ)) := by
    have hc : ContinuousAt b (s,0) :=
      continuousAt_fst.prodMk ((back_cont x i).comp (f := Prod.snd) (continuousAt_snd (p := (s,0))))
    simpa only [b,back_zero] using hc.tendsto
  have hc : Continuous (fun q : S × ℂ => 1 + bend x (v q.1) i * q.2) :=
    continuous_const.add ((((bend_cont x i).comp hs).comp continuous_fst).mul continuous_snd)
  have hc' : Continuous (fun q : S × ℂ => point x i + q.2) :=
    continuous_const.add continuous_snd
  filter_upwards [he.eventually (h.near i.succ s),
    (hc.continuousAt (x := (s,0))).eventually_ne (y := 0) (by simp),
    (hc'.continuousAt (x := (s,0))).eventually_ne (y := 0) (by simpa using point_ne x i)]
      with q hq hk hd
  apply OnePoint.coe_injective
  rw [normalized_eq,conjugate_apply,chart_symm_nonzero _ hd]
  change chart (v q.1) (F q.1 (back x i q.2)) = _
  change F q.1 (back x i q.2) = (germ x (v q.1) i.succ (back x i q.2) : TwoSphere) at hq
  rw [hq,fractional_back x (v q.1) i hd hk]

end Punctured

end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
