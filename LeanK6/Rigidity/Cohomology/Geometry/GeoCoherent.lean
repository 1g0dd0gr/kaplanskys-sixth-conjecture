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

public import LeanK6.Rigidity.Cohomology.Geometry.GeoEndpoints

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Checking an arbitrary multiplicative assignment on permutation braids
only requires checking adjacent *length-increasing* products. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo
open Set Topology
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
open LeanK6.ColoredSpheres.Braid DiskBraids
variable {m : ℕ}


variable {G : Type*} [Group G] {F : Perm m → G}

structure Coherent (F : Perm m → G) : Prop where
  one : F 1 = 1
  step : ∀ (σ : Perm m) (a : Edge m), σ a.l < σ a.r → F (σ*a.s) = F σ * F a.s

namespace Coherent

variable (H : Coherent F)
include H

theorem far (a b : Edge m) (h : a.i+1 < b.i) :
    F a.s * F b.s = F b.s * F a.s := by
  have hab : a.s b.l < a.s b.r := by rw [a.s_far_l b h,a.s_far_r b h];exact b.lt
  have hba : b.s a.l < b.s a.r := by rw [a.far_s_l b h,a.far_s_r b h];exact a.lt
  rw [← H.step a.s b hab,← H.step b.s a hba,a.far b h]

theorem three (a b : Edge m) (h : a.i+1 = b.i) :
    F a.s * F b.s * F a.s = F b.s * F a.s * F b.s := by
  have e := a.touch b h
  have hb : a.l < b.r := a.lt.trans (e ▸ b.lt : a.r < b.r)
  have h1 : a.s b.l < a.s b.r := by rw [a.touch_right b h,← e,a.s_r];exact hb
  have h2 : b.s a.l < b.s a.r := by rw [a.touch_left b h,e,b.s_l];exact hb
  have h3 : (a.s*b.s) a.l < (a.s*b.s) a.r := by
    rw [Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,a.touch_left b h,a.s_l,e,b.s_l,
      a.touch_right b h]
    exact b.lt
  have h4 : (b.s*a.s) b.l < (b.s*a.s) b.r := by
    rw [Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,a.touch_right b h,b.s_r,← e,a.s_r,
      a.touch_left b h]
    exact a.lt
  rw [← H.step a.s b h1,← H.step b.s a h2,← H.step (a.s*b.s) a h3,
    ← H.step (b.s*a.s) b h4,a.three b h]

def letters (F : Perm m → G) (i : ℕ) : G :=
  if h : i+1 < m then F (Edge.s (m:=m) ⟨i,h⟩) else 1

theorem letters_rel : Relations m (letters F) where
  small i h := dite_eq_right (not_lt.mpr h)
  far i j h := by
    unfold letters
    split_ifs with hi hj hj <;> try simp
    exact H.far ⟨i,hi⟩ ⟨j,hj⟩ h
  three i h := by
    have hi : i+1 < m := by omega
    simp only [letters,dite_eq_left hi,dite_eq_left (show i+1+1 < m from h)]
    exact H.three ⟨i,hi⟩ ⟨i+1,h⟩ rfl

def lift (H : Coherent F) : Disk m →* G := H.letters_rel.lift

theorem lift_gen (a : Edge m) : H.lift (gen m a.i) = F a.s := by
  rw [lift,Relations.lift_gen,letters,dite_eq_left a.bound]

theorem lift_positive (σ : Perm m) : H.lift (positive σ) = F σ := by
  induction hlen : (inversions σ).card using Nat.strong_induction_on generalizing σ with
  | ind n ih =>
    subst n
    by_cases hd : ∃ a, desc σ a
    · obtain ⟨a,ha⟩ := hd
      have hh : (σ*a.s) a.l < (σ*a.s) a.r := by simp; exact ha
      rw [positive.rule _ a ha,map_mul,H.lift_gen,ih _ (drop _ _ ha) _ rfl,
        ← H.step _ a hh,mul_assoc,a.s_mul_s,mul_one]
    · rw [no_desc _ hd,positive.one,map_one,H.one]

end Coherent
end LeanK6.PeriodMaps.Sphere.Geo
