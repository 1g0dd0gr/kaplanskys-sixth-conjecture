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

public import LeanK6.Rigidity.SphereActions.Flat
public import LeanK6.ColoredSpheres.Cabling.Twisted
public import LeanK6.Rigidity.Cohomology.Geometry.GeoIdentification
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

@[expose] public section

set_option autoImplicit false

/-! §4.1. The braid of a moving configuration, read by the lexicographic
order of the marks. The half turn of a disk with t consecutive marks reads
as the positive half twist of the t strands, and its square is the full
twist on those strands. -/
noncomputable section
namespace LeanK6.PeriodMaps.Spheres
open Topology Filter
open LeanK6.ColoredSpheres.Braid.DiskBraids
open LeanK6.PeriodMaps.Sphere.Geo

variable {m : ℕ}

/-- The braid between two nearby configurations. -/
def cross (x y : Conf m) : Disk m := positive ((rank x)⁻¹ * rank y)

theorem cross_gauge {c : Sheet m} {σ : Perm m} {x : Conf m} (hx : permute σ x ∈ Sheet.area c) :
    ∀ᶠ y in 𝓝 x, cross x y = (Sheet.gauge c (q x))⁻¹ * Sheet.gauge c (q y) := by
  have hm := (permute σ).continuous.continuousAt (x := x)
  have val {w : Conf m} (h : permute σ w ∈ Sheet.area c) :
      Sheet.gauge c (q w) = positive (rank (permute σ w)) := by
    rw [← q_permute σ w,Sheet.gauge_q h]
  filter_upwards [hm.eventually ((Sheet.open_area c).eventually_mem hx),
    hm.eventually (Sheet.eventually_inc hx)] with y hy hi
  rw [val hx,val hy,positive.extend hi,inv_mul_cancel_left,cross,rank_permute,rank_permute]
  congr 1
  group

variable (m) in
/-- The transport of configurations with values in the braid group. -/
def crossing : Step (Conf m) (Disk m) where
  val := cross
  germ x := by
    obtain ⟨c,z,hz,e⟩ := Sheet.cov (q x)
    obtain ⟨σ,hσ⟩ := ((full m).orbit x z).mp e.symm
    have hx : permute σ x ∈ Sheet.area c := by
      change permute σ x = z at hσ
      rwa [hσ]
    have near : ∀ᶠ y in 𝓝 x, permute σ y ∈ Sheet.area c :=
      ((permute σ).continuous.continuousAt (x := x)).eventually
        ((Sheet.open_area c).eventually_mem hx)
    have h₁ := cross_gauge hx
    filter_upwards [near,h₁,h₁.eventually_nhds] with y hy e₁ e₂
    filter_upwards [cross_gauge hy,e₂] with w f₁ f₂
    rw [f₂,e₁,f₁]
    group

/-- The first mark comes before the second one. -/
def Front (v : ℂ) : Prop := 0 < v.re ∨ v.re = 0 ∧ 0 < v.im

theorem rank_front (x : Conf m) (i j : Fin m) :
    (rank x).symm i < (rank x).symm j ↔ Front (x.val j - x.val i) := by
  rw [rank_lt,Front,Complex.sub_re,Complex.sub_im,sub_pos,sub_eq_zero,sub_pos]
  constructor
  · rintro (h | ⟨a,b⟩)
    · exact Or.inl h
    · exact Or.inr ⟨a.symm,b⟩
  · rintro (h | ⟨a,b⟩)
    · exact Or.inl h
    · exact Or.inr ⟨a.symm,b⟩

theorem front_exp {ρ β : ℝ} (hρ : 0 < ρ) (h₁ : -(Real.pi/2) < β) (h₂ : β ≤ 3*Real.pi/2) :
    Front (ρ * Complex.exp (β * Complex.I)) ↔ β ≤ Real.pi/2 := by
  have re : (ρ * Complex.exp (β * Complex.I)).re = ρ * Real.cos β := by
    rw [Complex.re_ofReal_mul,Complex.exp_ofReal_mul_I_re]
  have im : (ρ * Complex.exp (β * Complex.I)).im = ρ * Real.sin β := by
    rw [Complex.im_ofReal_mul,Complex.exp_ofReal_mul_I_im]
  rw [Front,re,im]
  constructor
  · intro h
    by_contra hc
    rw [not_le] at hc
    rcases h₂.eq_or_lt with e | e
    · have c : Real.cos β = 0 := by
        rw [e,show 3*Real.pi/2 = Real.pi/2 + Real.pi by ring,Real.cos_add_pi,Real.cos_pi_div_two,
          neg_zero]
      have s : Real.sin β = -1 := by
        rw [e,show 3*Real.pi/2 = Real.pi/2 + Real.pi by ring,Real.sin_add_pi,Real.sin_pi_div_two]
      rw [c,s,mul_zero] at h
      rcases h with h | h
      · exact lt_irrefl _ h
      · linarith [h.2]
    · have c : Real.cos β < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt hc (by linarith)
      have := mul_neg_of_pos_of_neg hρ c
      rcases h with h | h
      · linarith
      · linarith [h.1]
  · intro h
    rcases h.eq_or_lt with e | e
    · right
      rw [e,Real.cos_pi_div_two,Real.sin_pi_div_two,mul_zero,mul_one]
      exact ⟨rfl,hρ⟩
    · left
      exact mul_pos hρ (Real.cos_pos_of_mem_Ioo ⟨h₁,e⟩)

theorem front_arg {v : ℂ} (h : Front v) :
    v ≠ 0 ∧ -(Real.pi/2) < v.arg ∧ v.arg ≤ Real.pi/2 := by
  have h0 : v ≠ 0 := by
    rintro rfl
    rcases h with h | h
    · exact lt_irrefl _ h
    · exact lt_irrefl _ h.2
  have a : |v.arg| ≤ Real.pi/2 := by
    rw [Complex.abs_arg_le_pi_div_two_iff]
    rcases h with h | h
    · exact h.le
    · exact h.1.ge
  refine ⟨h0,?_,(abs_le.mp a).2⟩
  refine lt_of_le_of_ne (abs_le.mp a).1 fun e => ?_
  rcases h with h | h
  · have : |v.arg| < Real.pi/2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h)
    rw [← e,abs_neg,abs_of_pos (by positivity)] at this
    exact lt_irrefl _ this
  · have := Complex.arg_nonneg_iff.mpr h.2.le
    linarith [Real.pi_pos]

/-- The turn of a vector by the angle θ. -/
def spinBy (θ : ℝ) (v : ℂ) : ℂ := Complex.exp (θ * Complex.I) * v

theorem front_spin {v : ℂ} (h : Front v) {θ : ℝ} (h₀ : 0 ≤ θ) (h₁ : θ ≤ Real.pi) :
    Front (spinBy θ v) ↔ v.arg + θ ≤ Real.pi/2 := by
  obtain ⟨hv,a,b⟩ := front_arg h
  have e : spinBy θ v = (‖v‖ : ℂ) * Complex.exp (((v.arg + θ : ℝ) : ℂ) * Complex.I) := by
    conv_lhs => rw [spinBy,← Complex.norm_mul_exp_arg_mul_I v]
    rw [mul_left_comm,← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [e]
  exact front_exp (norm_pos_iff.mpr hv) (by linarith) (by linarith)

theorem front_not {v : ℂ} (h : v ≠ 0) : ¬ Front v ↔ Front (-v) := by
  unfold Front
  rw [Complex.neg_re,Complex.neg_im,neg_pos,neg_pos,neg_eq_zero]
  constructor
  · intro n
    rcases lt_trichotomy v.re 0 with a | a | a
    · exact Or.inl a
    · rcases lt_trichotomy v.im 0 with b | b | b
      · exact Or.inr ⟨a,b⟩
      · exact absurd (Complex.ext a b) h
      · exact absurd (Or.inr ⟨a,b⟩) n
    · exact absurd (Or.inl a) n
  · rintro (a | ⟨a,b⟩) (c | ⟨c,d⟩) <;> linarith

end LeanK6.PeriodMaps.Spheres
end
