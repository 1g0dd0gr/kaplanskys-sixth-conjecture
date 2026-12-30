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

public import LeanK6.Rigidity.TangentDirections.Extension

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

def segment (u : ℂ) (s : I) := 1 + s.val • (u-1)

theorem segment_zero (u : ℂ) : segment u 0 = 1 := by simp [segment]

theorem segment_end (u : ℂ) : segment u 1 = u := by simp [segment]

theorem segment_static (s : I) : segment 1 s = 1 := by simp [segment]

theorem segment_pos {u : ℂ} (hu : 0 < u.re) (s : I) : 0 < (segment u s).re := by
  simp only [segment,Complex.real_smul,Complex.add_re,Complex.one_re,Complex.mul_re,
    Complex.ofReal_re,Complex.sub_re,Complex.ofReal_im,zero_mul,sub_zero]
  rcases eq_or_lt_of_le s.property.1 with e|e
  · rw [←e,zero_mul,add_zero]; exact one_pos
  nlinarith [s.property.2,mul_pos e hu]

theorem segment_continuous {S : Type*} [TopologicalSpace S] {u : S → ℂ}
    {v : S → I} (hu : Continuous u) (hv : Continuous v) :
    Continuous fun x => segment (u x) (v x) :=
  continuous_const.add ((continuous_subtypeVal.comp hv).smul (hu.sub continuous_const))

theorem increment_continuous {S : Type*} [TopologicalSpace S] {u v : S → ℂ}
    (hu : Continuous u) (hv : Continuous v) (hp : ∀ s, 0 < (u s).re) :
    Continuous fun s => increment (u s) (v s) :=
  (hu.re.inv₀ (fun t => (hp t).ne')).smul (hv.sub hu)

theorem increment_self (u : ℂ) : increment u u = 0 := by simp [increment]

variable {a : I → ℂ}

theorem small_steps (ha : Continuous a) (hp : ∀ t, 0 < (a t).re) :
    ∃ n : ℕ, ∀ j, j ≤ n → ∀ t : I,
      ‖increment (segment (a t) (cut n j)) (segment (a t) (cut n (j+1)))‖ < allowance := by
  let g (q : (I × I) × I) := increment (segment (a q.1.1) q.1.2) (segment (a q.1.1) q.2)
  have c : Continuous g :=
    increment_continuous (segment_continuous (ha.comp (continuous_fst.comp continuous_fst))
      (continuous_snd.comp continuous_fst))
      (segment_continuous (ha.comp (continuous_fst.comp continuous_fst)) continuous_snd)
      (fun _ => segment_pos (hp _) _)
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous c) _ allowance_pos
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hδ
  refine ⟨n,fun j hj t => ?_⟩
  have e : dist (cut n j) (cut n (j+1)) < δ := by
    simpa only [one_mul] using (cut_dist n j hj 1).trans_lt hn
  have k := h (a := ((t,cut n j),cut n (j+1))) (b := ((t,cut n j),cut n j))
    (by rw [Prod.dist_eq,dist_self,dist_comm (cut n (j+1))]; exact max_lt hδ e)
  simpa only [g,increment_self,dist_zero_right] using k

theorem linear_step (ha : Continuous a) (hs : ∀ t, ‖a t‖ < allowance)
    (p : ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ F : PlaneFamily I, Extension p ρ (fun t z => z + z.re • a t) F ∧
      (∀ t, a t = 0 → ∀ z, F.move t z = z) ∧ ∀ t, PlaneRegular (F.move t) := by
  let w : LocalFamily := fun t z => z.re • a t
  have hw : SmallOn w (2*(ρ/2)) := by
    refine ⟨fun t => by simp [w],fun t z _ => ?_,fun t z v _ _ => ?_⟩
    · exact (continuous_snd.re.smul (ha.comp continuous_fst)).continuousAt
    change ‖z.re • a t - v.re • a t‖ ≤ _
    rw [←sub_smul,norm_smul,Real.norm_eq_abs,←Complex.sub_re,mul_comm]
    exact mul_le_mul (hs t).le (Complex.abs_re_le_norm _) (abs_nonneg _) allowance_pos.le
  obtain ⟨F,hF,idF,kF⟩ := hw.extend (half_pos hρ) p ρ (by linarith)
  refine ⟨F,hF,fun t ht => idF t (fun z _ => by simp [w,ht]),fun t => kF t ?_⟩
  intro z _
  exact (Complex.reCLM.smulRight (a t)).contDiff.contDiffAt

end Tangent

end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
