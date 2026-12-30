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

open Topology Filter Local
open scoped OnePoint

namespace Punctured.Bending

variable {S : Type*} [TopologicalSpace S] {k : S → ℂ} {R : ℝ}

def collar (hk : Continuous k) (hr : 0 < R) (hb : ∀ s, ‖k s‖ < R) : PlaneFamily S where
  move s z := z + (-k s / R) * (weight R z : ℂ)
  continuous := by
    unfold weight
    exact continuous_snd.add ((((hk.comp continuous_fst).neg.div_const _).mul
      (Complex.continuous_ofReal.comp
        ((continuous_const.sub ((continuous_snd.norm.sub continuous_const).max
          continuous_const)).max continuous_const))))
  bijective s := by
    have ha : ‖(-k s / R : ℂ)‖ < 1 := by
      rw [norm_div,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
      exact (div_lt_one hr).mpr (hb s)
    apply perturb_bijective (f := fun z => -k s / R * (weight R z : ℂ)) (norm_nonneg _) ha
    intro z w
    rw [← mul_sub,norm_mul]
    exact mul_le_mul_of_nonneg_left (weight_bound_sub _ _ _) (norm_nonneg _)
  support := by
    refine ⟨2*R,by positivity,fun s z hz => ?_⟩
    simp [weight_outer hr hz]

variable (hk : Continuous k) (hr : 0 < R) (hb : ∀ s, ‖k s‖ < R)

def outer (s : S) : Ambient :=
  (Homeomorph.addLeft (k s)).onePointCongr * (collar hk hr hb).sphere s

theorem outer_continuous [CompactSpace S] [T2Space S] :
    Continuous fun q : S × TwoSphere => outer hk hr hb q.1 q.2 := by
  have hc := continuous_extend (fun s => Homeomorph.addLeft (k s))
    ((hk.comp continuous_fst).add continuous_snd)
    (((hk.comp continuous_fst).neg).add continuous_snd)
  exact hc.comp (continuous_fst.prodMk (collar hk hr hb).continuous_sphere)

theorem outer_infty (s : S) : outer hk hr hb s ∞ = ∞ := rfl

theorem outer_apply (s : S) (w : ℂ) :
    outer hk hr hb s w = (↑(k s + (w + (-k s / R) * (weight R w : ℂ))) : TwoSphere) := rfl

theorem outer_frozen (s : S) (hs : k s = 0) : outer hk hr hb s = 1 := by
  apply Homeomorph.ext
  intro z
  cases z using OnePoint.rec with
  | infty => rfl
  | coe w => simp [outer_apply,hs]

theorem outer_fixed (s : S) (w : ℂ) (h : ‖w‖ ≤ R) :
    outer hk hr hb s w = (w : TwoSphere) := by
  rw [outer_apply,weight_inner hr h,div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr.ne')]
  congr 1
  abel

theorem outer_far (s : S) (w : ℂ) (h : 2*R ≤ ‖w‖) :
    outer hk hr hb s w = (↑(k s + w) : TwoSphere) := by
  simp [outer_apply,weight_outer hr h]

def single (p : ℂ) (s : S) : Ambient :=
  (window p 1 one_ne_zero)⁻¹ * outer hk hr hb s * window p 1 one_ne_zero

theorem single_apply (p : ℂ) (s : S) (w : TwoSphere) :
    single hk hr hb p s w =
      (window p 1 one_ne_zero).symm (outer hk hr hb s (window p 1 one_ne_zero w)) := rfl

theorem single_continuous [CompactSpace S] [T2Space S] (p : ℂ) :
    Continuous fun q : S × TwoSphere => single hk hr hb p q.1 q.2 :=
  (window p 1 one_ne_zero).continuous_symm.comp ((outer_continuous hk hr hb).comp
    (continuous_fst.prodMk ((window p 1 one_ne_zero).continuous.comp continuous_snd)))

theorem single_frozen (p : ℂ) (s : S) (hs : k s = 0) : single hk hr hb p s = 1 := by
  rw [single,outer_frozen hk hr hb s hs,mul_one,inv_mul_cancel]

theorem single_infty (p : ℂ) (s : S) : single hk hr hb p s ∞ = ∞ := by
  have h : window p 1 one_ne_zero ∞ = ((0 : ℂ) : TwoSphere) := rfl
  rw [single_apply,h,outer_fixed hk hr hb s _ (by rw [norm_zero]; exact hr.le),
    ← h,Homeomorph.symm_apply_apply]

theorem single_far (p : ℂ) (s : S) {w : ℂ} (hw : 1/R ≤ ‖w-p‖) :
    single hk hr hb p s w = (w : TwoSphere) := by
  have hn := (one_div_pos.mpr hr).trans_le hw
  have he := window_finite (p := p) (z := w) one_ne_zero
    (sub_ne_zero.mp (norm_pos_iff.mp hn))
  have hz : ‖(1 : ℂ)/(w-p)‖ ≤ R := by
    rw [norm_div,norm_one,div_le_iff₀ hn,mul_comm]
    exact (div_le_iff₀ hr).mp hw
  rw [single_apply,he,outer_fixed hk hr hb s _ hz,← he,Homeomorph.symm_apply_apply]

theorem single_near (p : ℂ) (s : S) {d : ℂ} (hd : ‖d‖ ≤ 1/(2*R)) :
    single hk hr hb p s (p+d) = (↑(p + d/(1+k s*d)) : TwoSphere) := by
  rw [single_apply]
  by_cases hn : d = 0
  · rw [hn,add_zero,zero_div,add_zero,window_at,outer_infty]
    exact (window p 1 one_ne_zero).symm_apply_eq.mpr (window_at _ _ _).symm
  have h₁ : 2*R ≤ ‖(1 : ℂ) / d‖ := by
    rw [norm_div,norm_one,le_div_iff₀ (norm_pos_iff.mpr hn),mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 2*R)).mp hd
  have h₂ : k s + 1/d ≠ 0 := by
    intro he
    have h₃ : 1/d = -k s := eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact he)
    rw [h₃,norm_neg] at h₁
    linarith [hb s]
  rw [window_finite _ (show p+d ≠ p from fun h =>
    hn (add_left_cancel (h.trans (add_zero _).symm))),add_sub_cancel_left,outer_far hk hr hb s _ h₁,
    window_symm_finite _ h₂]
  congr 2
  have he : k s + 1 / d = (1 + k s*d)/d := by field_simp; ring
  rw [he,one_div,inv_div]

end Punctured.Bending

end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
