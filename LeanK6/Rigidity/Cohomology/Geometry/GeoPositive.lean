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

public import LeanK6.Rigidity.Cohomology.Geometry.GeoInversions

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Independence of the reduced positive lift: elementary diamond proof. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo
open Set Topology
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
open LeanK6.ColoredSpheres.Braid DiskBraids
variable {m : ℕ}


open Classical in
def positive (σ : Perm m) : Disk m :=
  if h : ∃ a, desc σ a then positive (σ*h.choose.s) * gen m h.choose.i else 1
termination_by (inversions σ).card
decreasing_by exact drop σ _ h.choose_spec

namespace positive

def Rule (σ : Perm m) : Prop :=
  ∀ a, desc σ a → positive σ = positive (σ*a.s) * gen m a.i

theorem diamond {σ : Perm m} {a b : Edge m}
    (ih : ∀ τ : Perm m, (inversions τ).card < (inversions σ).card → Rule τ)
    (da : desc σ a) (db : desc σ b) (h : a.i < b.i) :
    positive (σ*a.s) * gen m a.i = positive (σ*b.s) * gen m b.i := by
  have ea := drop σ a da
  have eb := drop σ b db
  rcases eq_or_lt_of_le (show a.i + 1 ≤ b.i from h) with he | he
  · have h1 := a.touch b he
    have h2 : σ b.r < σ a.l := db.trans (h1 ▸ da : σ b.l < σ a.l)
    have dab : desc (σ*a.s) b := by
      simp only [desc,Equiv.Perm.mul_apply,a.touch_right b he,← h1,a.s_r]
      exact h2
    have dba : desc (σ*b.s) a := by
      simp only [desc,Equiv.Perm.mul_apply,a.touch_left b he,h1,b.s_l]
      exact h2
    have daba : desc (σ*a.s*b.s) a := by
      simp only [desc,Equiv.Perm.mul_apply,a.touch_left b he,a.s_l,h1,b.s_l,
        a.touch_right b he]
      exact db
    have dbab : desc (σ*b.s*a.s) b := by
      simp only [desc,Equiv.Perm.mul_apply,a.touch_right b he,b.s_r,← h1,a.s_r,
        a.touch_left b he]
      exact da
    have art := (relations m).three a.i (by have := b.bound;omega)
    rw [show a.i+1 = b.i from he] at art
    rw [ih _ ea b dab,ih _ eb a dba,
      ih _ ((drop _ _ dab).trans ea) a daba,ih _ ((drop _ _ dba).trans eb) b dbab,
      mul_assoc σ a.s b.s,mul_assoc σ b.s a.s,mul_assoc σ _ a.s,
      mul_assoc σ _ b.s,a.three b he]
    simp only [mul_assoc] at art ⊢
    rw [art]
  · have dab : desc (σ*a.s) b := by
      simp only [desc,Equiv.Perm.mul_apply,a.s_far_l b he,a.s_far_r b he]
      exact db
    have dba : desc (σ*b.s) a := by
      simp only [desc,Equiv.Perm.mul_apply,a.far_s_l b he,a.far_s_r b he]
      exact da
    rw [ih _ ea b dab, ih _ eb a dba,mul_assoc σ a.s,mul_assoc σ b.s,a.far b he,
      mul_assoc,mul_assoc _ (gen m a.i),(relations m).far _ _ he]

theorem rule (σ : Perm m) : Rule σ := by
  induction hu : (inversions σ).card using Nat.strong_induction_on generalizing σ with
  | ind n ih =>
    subst n
    intro a da
    have h : ∃ b, desc σ b := ⟨a,da⟩
    rw [positive,dite_eq_left h]
    have ht : ∀ τ : Perm m, (inversions τ).card < (inversions σ).card → Rule τ :=
      fun τ lt => ih _ lt τ rfl
    rcases lt_trichotomy h.choose.i a.i with he|he|he
    · exact diamond ht h.choose_spec da he
    · have eq : h.choose = a := by
        cases a with | mk i hi =>
          generalize h.choose = b at *
          cases b
          congr
      rw [eq]
    · exact (diamond ht da h.choose_spec he).symm

@[simp] theorem one (m : ℕ) : positive (1 : Perm m) = 1 := by
  have hn : ¬∃ a, desc (1 : Perm m) a := by
    rintro ⟨a,ha⟩
    exact a.lt.not_gt ha
  rw [positive,dite_eq_right hn]

theorem ascend {σ : Perm m} {a : Edge m} (h : σ a.l < σ a.r) :
    positive (σ*a.s) = positive σ * gen m a.i := by
  have hd : desc (σ*a.s) a := by simp [desc,h]
  simpa [mul_assoc] using rule _ a hd

@[simp] theorem edge (a : Edge m) : positive a.s = gen m a.i := by
  simpa using ascend (σ := 1) (a := a) a.lt

theorem extend {x y : Perm m} (h : inversions x ⊆ inversions y) :
    positive y = positive x * positive (x⁻¹*y) := by
  induction hlen : (inversions y).card using Nat.strong_induction_on generalizing y with
  | ind n ih =>
    subst n
    by_cases hd : ∃ a, desc (x⁻¹*y) a
    · obtain ⟨a,ha⟩ := hd
      have hy := desc_of_le h ha
      rw [rule _ a hy,rule _ a ha,ih _ (drop _ _ hy) (le_after h ha) rfl,
        mul_assoc x⁻¹,mul_assoc]
    · rw [no_desc _ hd,one,mul_one]
      exact congrArg positive ((inv_mul_eq_one.mp (no_desc _ hd)).symm)

end positive
end LeanK6.PeriodMaps.Sphere.Geo
