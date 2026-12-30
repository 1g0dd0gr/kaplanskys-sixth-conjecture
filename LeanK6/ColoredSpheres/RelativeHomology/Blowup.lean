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

public import LeanK6.ColoredSpheres.RelativeHomology.Pentagon
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-!
Positive coordinates in the blowup of 0 ≤ u ≤ v ≤ 1. Both collision ratios extend over
the exceptional edge of the parameter pentagon.
-/
noncomputable section
open Set Topology Filter
open scoped unitInterval
namespace LeanK6.PeriodMaps.Pentagon
set_option maxHeartbeats 500000

def X (p : Point) := p.val.1
def Y (p : Point) := p.val.2
def Z (p : Point) := 3 - X p - Y p
def l (p : Point) := 2 - X p
def r (p : Point) := 2 - Y p
def A (p : Point) := X p * r p
def B (p : Point) := Z p * l p * r p
def C (p : Point) := Y p * l p
def D (p : Point) := A p + B p + C p
def L (p : Point) := X p + Z p * l p
def R (p : Point) := Y p + Z p * r p

def u (p : Point) := A p / D p
def v (p : Point) := (A p + B p) / D p
def a (p : Point) := X p / L p
def b (p : Point) := Y p / R p

theorem nonneg (p : Point) :
    0 ≤ X p ∧ 0 ≤ Y p ∧ 0 ≤ Z p ∧ 0 ≤ l p ∧ 0 ≤ r p := by
  obtain ⟨i,j,k,h,m⟩ := p.property
  refine ⟨i,k,?_,sub_nonneg.mpr j,sub_nonneg.mpr h⟩
  unfold Z X Y
  linarith

theorem L_pos (p : Point) : 0 < L p := by
  obtain ⟨hx,hy,hz,hl,hr⟩ := nonneg p
  rcases hx.eq_or_lt with h|h
  · have hp : 0 < Z p := by unfold Z; unfold r at hr; linarith
    have hq : 0 < l p := by unfold l; linarith
    exact add_pos_of_nonneg_of_pos hx (mul_pos hp hq)
  exact add_pos_of_pos_of_nonneg h (mul_nonneg hz hl)

theorem R_pos (p : Point) : 0 < R p := by
  obtain ⟨hx,hy,hz,hl,hr⟩ := nonneg p
  rcases hy.eq_or_lt with h|h
  · have hp : 0 < Z p := by unfold Z; unfold l at hl; linarith
    have hq : 0 < r p := by unfold r; linarith
    exact add_pos_of_nonneg_of_pos hy (mul_pos hp hq)
  exact add_pos_of_pos_of_nonneg h (mul_nonneg hz hr)

theorem AB (p : Point) : A p + B p = L p * r p := by unfold A B L; ring
theorem BC (p : Point) : B p + C p = R p * l p := by unfold B C R; ring

theorem D_pos (p : Point) : 0 < D p := by
  obtain ⟨hx,hy,hz,hl,hr⟩ := nonneg p
  rw [D,AB,C]
  rcases hr.eq_or_lt with h|h
  · have hq : 0 < l p := by unfold r at h; unfold Z at hz; unfold l; linarith
    have hp : 0 < Y p := by unfold r at h; linarith
    exact add_pos_of_nonneg_of_pos (mul_nonneg (L_pos p).le hr) (mul_pos hp hq)
  exact add_pos_of_pos_of_nonneg (mul_pos (L_pos p) h) (mul_nonneg hy hl)

theorem incidence (p : Point) : u p = a p * v p ∧ 1 - v p = b p * (1 - u p) := by
  have hd := (D_pos p).ne'
  have hl := (L_pos p).ne'
  have hr := (R_pos p).ne'
  unfold u a v b
  constructor
  · rw [AB,A]; field_simp
  · have h₁ : 1 - (A p + B p) / D p = C p / D p := by field_simp; unfold D; ring
    have h₂ : 1 - A p / D p = (B p + C p) / D p := by field_simp; unfold D; ring
    rw [h₁,h₂,BC,C]; field_simp

theorem box (p : Point) :
    0 ≤ u p ∧ u p ≤ v p ∧ v p ≤ 1 ∧ a p ∈ I ∧ b p ∈ I := by
  obtain ⟨hx,hy,hz,hl,hr⟩ := nonneg p
  have hd := D_pos p
  have hL := L_pos p
  have hR := R_pos p
  refine ⟨div_nonneg (mul_nonneg hx hr) hd.le,div_le_div_of_nonneg_right
    (le_add_of_nonneg_right (mul_nonneg (mul_nonneg hz hl) hr)) hd.le,?_,?_,?_⟩
  · exact (div_le_one hd).mpr (le_add_of_nonneg_right (mul_nonneg hy hl))
  · exact ⟨div_nonneg hx hL.le,(div_le_one hL).mpr (le_add_of_nonneg_right (mul_nonneg hz hl))⟩
  · exact ⟨div_nonneg hy hR.le,(div_le_one hR).mpr (le_add_of_nonneg_right (mul_nonneg hz hr))⟩

theorem continuous_chart : Continuous u ∧ Continuous v ∧ Continuous a ∧ Continuous b := by
  have hx : Continuous X := continuous_fst.comp continuous_subtype_val
  have hy : Continuous Y := continuous_snd.comp continuous_subtype_val
  have hz : Continuous Z := (continuous_const.sub hx).sub hy
  have hl : Continuous l := continuous_const.sub hx
  have hr : Continuous r := continuous_const.sub hy
  have hA : Continuous A := hx.mul hr
  have hB : Continuous B := (hz.mul hl).mul hr
  have hD : Continuous D := (hA.add hB).add (hy.mul hl)
  exact ⟨hA.div hD (fun p => (D_pos p).ne'),(hA.add hB).div hD (fun p => (D_pos p).ne'),
    hx.div (hx.add (hz.mul hl)) (fun p => (L_pos p).ne'),
    hy.div (hy.add (hz.mul hr)) (fun p => (R_pos p).ne')⟩

end LeanK6.PeriodMaps.Pentagon

