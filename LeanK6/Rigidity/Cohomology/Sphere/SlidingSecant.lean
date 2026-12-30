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

public import LeanK6.Rigidity.Cohomology.Sphere.SphereTracks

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

namespace PlaneFamily

variable {m : ℕ} (f : PlaneFamily I) (x : Ordered m)

def slide (w : ℂ) (t : I) : Ordered m :=
  (⟨fun i => f.move t (center x i + w) - w,by
      intro i j h
      exact x.1.property (add_right_cancel ((f.bijective t).1 (sub_left_inj.mp h)))⟩,
    fun i => ⟨(f.move t (center x i + w + 1) - f.move t (center x i + w)) * tangent x i,
      mul_ne_zero (sub_ne_zero.mpr (Function.Injective.ne (f.bijective t).1
        (by simp))) (tangent_ne _ _)⟩)

theorem slide_continuous : Continuous fun q : ℂ × I => f.slide x q.1 q.2 := by
  refine ((continuous_pi fun i => ?_).subtype_mk _).prodMk
    (continuous_pi fun i => Continuous.subtype_mk ?_ _)
  · exact (f.continuous.comp
      (continuous_snd.prodMk (continuous_const.add continuous_fst))).sub continuous_fst
  exact ((f.continuous.comp (continuous_snd.prodMk ((continuous_const.add continuous_fst).add
    continuous_const))).sub (f.continuous.comp
      (continuous_snd.prodMk (continuous_const.add continuous_fst)))).mul continuous_const

theorem slide_static (w : ℂ) (t : I)
    (h : ∀ i, f.move t (center x i + w) = center x i + w)
    (k : ∀ i, f.move t (center x i + w + 1) = center x i + w + 1) :
    f.slide x w t = x := by
  refine Prod.ext (Subtype.ext (funext fun i => ?_)) (funext fun i => Subtype.ext ?_)
  · change f.move t (center x i + w) - w = center x i
    rw [h,add_sub_cancel_right]
  change (f.move t (center x i + w + 1) - f.move t (center x i + w)) * tangent x i = tangent x i
  rw [h,k,add_sub_cancel_left,one_mul]

theorem slide_far : ∃ w, ∀ t, f.slide x w t = x := by
  obtain ⟨R,hR,h⟩ := f.support
  obtain ⟨B,hB,hb⟩ := Local.radius (ContinuousMap.const Unit x)
  let w : ℂ := (↑(R+B+1) : ℂ)
  have hw : ‖w‖ = R+B+1 := by
    rw [show w = (↑(R+B+1) : ℂ) from rfl,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (by positivity)]
  have hn (z u : ℂ) : ‖z‖ - ‖u‖ ≤ ‖z+u‖ := by
    simpa only [norm_neg,sub_neg_eq_add] using norm_sub_norm_le z (-u)
  have hw' (i : Fin m) : R + 1 ≤ ‖center x i + w‖ := by
    rw [add_comm (center x i) w]
    have e : ‖center x i‖ ≤ B := hb () i
    exact (show R+1 ≤ ‖w‖ - ‖center x i‖ by linarith).trans (hn _ _)
  refine ⟨w,fun t => f.slide_static _ _ t (fun i => h _ _ (by linarith [hw' i])) (fun i => h _ _ ?_)⟩
  apply le_trans _ (hn _ _)
  rw [norm_one]
  linarith [hw' i]

variable (h₀ : ∀ w, f.move 0 w = w) (h₁ : ∀ w, f.move 1 w = w)

def slidePath (h₀ : ∀ w, f.move 0 w = w) (h₁ : ∀ w, f.move 1 w = w) : Path x x where
  toFun := f.slide x 0
  continuous_toFun := (f.slide_continuous x).comp (continuous_const.prodMk continuous_id)
  source' := f.slide_static _ _ _ (fun _ => h₀ _) (fun _ => h₀ _)
  target' := f.slide_static _ _ _ (fun _ => h₁ _) (fun _ => h₁ _)

theorem slide_null : (f.slidePath x h₀ h₁).Homotopic (Path.refl _) := by
  obtain ⟨w,h⟩ := f.slide_far x
  refine ⟨{ toFun := fun q => f.slide x ((q.1.val : ℂ) * w) q.2
            continuous_toFun := (f.slide_continuous x).comp (Continuous.prodMk
              ((Complex.continuous_ofReal.comp continuous_fst.subtypeVal).mul
                continuous_const) continuous_snd)
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · intro t
    simp only [show (0:I).val = 0 from rfl,Complex.ofReal_zero,zero_mul]
    rfl
  · intro t
    simp only [show (1:I).val = 1 from rfl,Complex.ofReal_one,one_mul,h]
    rfl
  intro s t ht
  change f.slide x ((s.val : ℂ) * w) t = f.slidePath x h₀ h₁ t
  rcases ht with ht|ht
  · rw [ht,Path.source]
    exact f.slide_static _ _ _ (fun _ => h₀ _) (fun _ => h₀ _)
  rw [Set.mem_singleton_iff] at ht
  rw [ht,Path.target]
  exact f.slide_static _ _ _ (fun _ => h₁ _) (fun _ => h₁ _)

end PlaneFamily

end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
