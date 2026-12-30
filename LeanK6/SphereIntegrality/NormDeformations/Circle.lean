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
public import LeanK6.SphereIntegrality.NormDeformations.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section
noncomputable section
namespace SphereIntegrality
open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 6200
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Tilt
open scoped RealInnerProductSpace Real
open Complex (I)
variable {P x y z d : ℝ}

def freq (P : ℝ) : ℝ := 2 * π / P

def phase (P x : ℝ) : ℂ := Complex.exp (((freq P * x : ℝ) : ℂ) * I)

def velocity (P x : ℝ) : ℂ := freq P • (I * phase P x)

def focus (P x : ℝ) : ℂ := (-(freq P)⁻¹) • (I * phase P x)

theorem freq_pos (hp : 0 < P) : 0 < freq P := by unfold freq; positivity

@[simp] theorem phase_norm (P x : ℝ) : ‖phase P x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem velocity_norm (hp : 0 < P) (x : ℝ) : ‖velocity P x‖ = freq P := by
  simp [velocity,Real.norm_eq_abs,abs_of_pos (freq_pos hp)]

theorem focus_norm (hp : 0 < P) (x : ℝ) : ‖focus P x‖ = (freq P)⁻¹ := by
  simp [focus,Real.norm_eq_abs,abs_of_pos (freq_pos hp)]

theorem focus_eval (hp : 0 < P) (x : ℝ) : ⟪focus P x,velocity P x⟫ = -1 := by
  rw [focus,velocity,real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq]
  simp [(freq_pos hp).ne']

theorem Cong.phase_eq (hp : 0 < P) (e : Cong P x y) : phase P x = phase P y := by
  obtain ⟨l,hl⟩ := e
  have h : freq P * x = freq P * y + (l:ℝ)*(2*π) := by
    rw [← sub_eq_iff_eq_add',← mul_sub,hl,freq]
    field_simp
  apply Complex.exp_eq_exp_iff_exists_int.mpr
  refine ⟨l,?_⟩
  rw [h]
  push_cast
  ring

theorem phase_sub (P x y : ℝ) : phase P (x-y) = phase P x / phase P y := by
  simp only [phase,mul_sub,Complex.ofReal_sub,sub_mul,Complex.exp_sub]

theorem phase_deriv (P x : ℝ) : HasDerivAt (phase P) (velocity P x) x := by
  have h := ((((hasDerivAt_id' x).const_mul (freq P)).ofReal_comp).mul_const I).cexp
  unfold phase velocity
  rw [Complex.real_smul,phase]
  convert h using 1
  push_cast
  ring

theorem phase_cont (P : ℝ) : Continuous (phase P) :=
  continuous_iff_continuousAt.mpr fun x => (phase_deriv P x).continuousAt

theorem phase_view_deriv (P x : ℝ) (v : ℂ) :
    HasDerivAt (fun t => ⟪v,phase P t⟫) ⟪v,velocity P x⟫ x := by
  simpa using ((hasDerivAt_const x v).inner ℝ (phase_deriv P x))

theorem chord_pos (hp : 0 < P) (hd : 0 ≤ d) (he : d ≤ P/2) :
    4*d/P ≤ ‖phase P d - 1‖ := by
  have f : 0 ≤ freq P * d / 2 := by have := freq_pos hp; positivity
  have g : freq P * d / 2 ≤ π / 2 := by
    unfold freq
    field_simp
    nlinarith [Real.pi_pos]
  unfold phase
  rw [mul_comm _ I,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs]
  apply le_trans _ (le_abs_self _)
  calc
    _ = 2 * (2 / π * (freq P * d / 2)) := by unfold freq; field_simp; ring
    _ ≤ _ := by linarith [Real.mul_le_sin f g]

theorem chord (hp : 0 < P) (e : Cong P d (y-x)) (he : |d| ≤ P/2) :
    4*|d|/P ≤ ‖phase P y - phase P x‖ := by
  have pos (a b t : ℝ) (h : Cong P t (a-b)) (ht : 0 ≤ t) (t' : t ≤ P/2) :
      4*t/P ≤ ‖phase P a - phase P b‖ := by
    have h₁ := chord_pos hp ht t'
    rw [h.phase_eq hp, phase_sub,div_sub_one (by simp [← norm_ne_zero_iff]),
      norm_div,phase_norm,div_one] at h₁
    exact h₁
  rcases le_total 0 d with h|h
  · rw [abs_of_nonneg h] at he ⊢
    exact pos y x d e h he
  · rw [abs_of_nonpos h] at he ⊢
    rw [norm_sub_rev]
    exact pos x y (-d) (by simpa only [neg_sub] using e.neg) (neg_nonneg.mpr h) he

theorem nearest (hp : 0 < P) (x : ℝ) : ∃ d, Cong P d x ∧ |d| ≤ P/2 := by
  have h := toIcoMod_mem_Ico hp (-(P/2)) x
  exact ⟨_,Cong.ico hp (-(P/2)) x,abs_le.mpr ⟨h.1,by linarith [h.2]⟩⟩

theorem cong_of_phase_eq (hp : 0 < P) (e : phase P y = phase P x) : Cong P y x := by
  obtain ⟨d,f,h⟩ := nearest hp (y-x)
  have b := chord hp f h
  rw [e,sub_self,norm_zero,div_nonpos_iff] at b
  have z : d = 0 := abs_eq_zero.mp (by rcases b with h|h <;> linarith [abs_nonneg d])
  subst d
  obtain ⟨k,hk⟩ := f
  exact ⟨-k,by rw [Int.cast_neg,neg_mul,← hk]; ring⟩


def reachRadius (n : ℕ) (P a : ℝ) : ℝ :=
  ((n:ℝ)+1)*(a+P+2)+P+(freq P)⁻¹

variable {n : ℕ} {a : ℝ}

theorem focus_inside (n : ℕ) (hp : 0 < P) (ha : 0 ≤ a) (x : ℝ) :
    ‖focus P x‖ < reachRadius n P a := by
  rw [focus_norm hp, reachRadius,lt_add_iff_pos_left]
  positivity

theorem reachRadius_pos (n : ℕ) (hp : 0 < P) (ha : 0 ≤ a) :
    0 < reachRadius n P a := (norm_nonneg _).trans_lt (focus_inside n hp ha 0)

theorem phase_guard (n : ℕ) (hp : 0 < P) (ha : 0 ≤ a)
    (e : phase P y ≠ phase P x) :
    ∃ v : ℂ, ‖v‖ ≤ reachRadius n P a ∧
      (⟪v,phase P y - phase P x⟫ < -a-P-1 ∨
        ∃ d, Cong P d (y-x) ∧ |d| < margin n P ∧ ⟪v,phase P y - phase P x⟫ + d < 0) := by
  let D := phase P y - phase P x
  let R := reachRadius n P a
  have hD : 0 < ‖D‖ := norm_pos_iff.mpr (sub_ne_zero.mpr e)
  have R₀ : 0 < R := reachRadius_pos n hp ha
  have pos := inv_pos.mpr (freq_pos hp)
  let v := (-R / ‖D‖) • D
  have hv : ‖v‖ = R := by
    rw [show v = (-R / ‖D‖) • D from rfl, norm_smul,Real.norm_eq_abs,abs_div,
      abs_neg,abs_of_pos R₀,abs_of_pos hD,div_mul_cancel₀ _ hD.ne']
  have he : ⟪v,phase P y - phase P x⟫ = -(R*‖D‖) := by
    change ⟪(-R / ‖D‖) • D,D⟫ = _
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq]; field_simp
  refine ⟨v,hv.le,?_⟩
  rw [he]
  obtain ⟨d,f,h⟩ := nearest hp (y-x)
  have u : 4*|d| ≤ ‖D‖ * P := (div_le_iff₀ hp).mp (chord hp f h)
  rcases lt_or_ge |d| (margin n P) with l|l
  · refine Or.inr ⟨d,f,l,?_⟩
    have r : P < R := by
      change P < ((n:ℝ)+1)*(a+P+2)+P+(freq P)⁻¹
      linarith [show 0 < ((n:ℝ)+1)*(a+P+2) by positivity]
    nlinarith [mul_lt_mul_of_pos_right r hD,le_abs_self d]
  · left
    have r : ((n:ℝ)+1)*(a+P+2) < R := by unfold R reachRadius; linarith
    have h₁ : P ≤ (((n:ℝ)+1)*‖D‖)*P := by
      nlinarith only [mul_le_mul_of_nonneg_left (show 4*margin n P ≤ ‖D‖*P by linarith)
        (show 0 ≤ (n:ℝ)+1 by positivity), margin_eq n P]
    have h₂ : 1 ≤ ((n:ℝ)+1)*‖D‖ :=
      (le_of_mul_le_mul_right (by simpa only [one_mul] using h₁) hp)
    nlinarith only [mul_lt_mul_of_pos_right r hD,mul_le_mul_of_nonneg_right h₂
      (show 0 ≤ a+P+2 by positivity)]

end Tilt
end SphereIntegrality
end
