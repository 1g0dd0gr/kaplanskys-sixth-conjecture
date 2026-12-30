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

public import LeanK6.Moduli.MarkedSpheres.Flags

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open LeanK6.PeriodMaps.Spheres
open Topology Filter Finset
open scoped Classical
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}

variable [NeZero r]

def phase (r : ℕ) [NeZero r] (i j : Fin m) : Twisted m r →* Phase r where
  toFun g := (turns m r g).val i j
  map_one' := by rw [map_one]; rfl
  map_mul' _ _ := by rw [map_mul]; rfl

def generator (r : ℕ) [NeZero r] : Phase r :=
  ⟨turn r ^ (2 : ℤ),(mem_rootsOfUnity' _ _).mpr (by rw [turn_zpow,ite_eq_left even_two])⟩

theorem generated (u : Phase r) : ∃ k : ℤ, generator r ^ k = u := by
  obtain ⟨k,hk⟩ := phase_index u
  exact ⟨k,Subtype.ext ((zpow_mul (turn r) 2 k).symm.trans hk)⟩

theorem diagonal_geo {a b : ℕ} (i : Fin m) :
    phase r i i (geo r m a b) =
      if a ≤ i.val ∧ i.val < b then (generator r)⁻¹ else 1 := by
  apply Subtype.ext
  change turn r ^ exponent (geoMotion m a b) i i = _
  rw [exponent,ite_eq_left rfl,geoMotion]
  simp only [span]
  split
  · change turn r ^ (2 * (-1 : ℤ)) = (turn r ^ (2 : ℤ))⁻¹
    rw [zpow_mul,zpow_neg_one]
  change turn r ^ (2 * (0 : ℤ)) = 1
  rw [mul_zero,zpow_zero]

theorem edge_geo {a b : ℕ} (hab : a < b) (hb : b ≤ m) {i j : Fin m} (h : i ≠ j) :
    phase r i j (geo r m a b) =
      if (a ≤ i.val ∧ i.val < b) ∧ (a ≤ j.val ∧ j.val < b) then generator r else 1 := by
  have lt : a + (b-a) ≤ m := by omega
  have ne : i.val ≠ j.val := fun e => h (Fin.ext e)
  apply Subtype.ext
  change turn r ^ exponent (geoMotion m a b) i j = _
  rw [exponent,ite_eq_right h]
  change turn r ^ total (windings m (twist m a (b-a))).left.toAdd i j = _
  rw [total,wind_twist lt,wind_twist lt]
  unfold block
  split_ifs <;> first | rfl | omega

variable {t s n a : ℕ} (J : Join t s n a)

theorem outer_mem {l u : ℕ} (i : Fin n) :
    (outerCut a s l ≤ i.val ∧ i.val < outerCut a s u) ↔
    (l ≤ (J.out i).val ∧ (J.out i).val < u) := by
  have := J.one
  rw [J.out_val]
  unfold outerCut
  split_ifs <;> omega

theorem inner_mem {l u : ℕ} (hu : u ≤ s) (i : Fin n) :
    (a + l ≤ i.val ∧ i.val < a + u) ↔
      i ∈ run n a s ∧ (l ≤ (J.into i).val ∧ (J.into i).val < u) := by
  rw [J.into_val,mem_run]
  split_ifs <;> omega

theorem outer_phase (i j : Fin n) (g : Twisted t r) :
    phase r i j (outerHom r J.sum J.mark J.one g) =
      if i ≠ j ∧ i ∈ run n a s ∧ j ∈ run n a s then
        (phase r (J.out i) (J.out i) g)⁻¹
      else phase r (J.out i) (J.out j) g := by
  let h : Twisted t r →* Phase r := if i ≠ j ∧ i ∈ run n a s ∧ j ∈ run n a s then
    (phase r (J.out i) (J.out i))⁻¹ else phase r (J.out i) (J.out j)
  have e : (phase r i j).comp (outerHom r J.sum J.mark J.one) = h := by
    apply MonoidHom.eq_of_eqOn_dense geo_generate
    rintro _ ⟨l,u,hlu,hu,rfl⟩
    rw [MonoidHom.comp_apply,outer_geo J.sum J.mark J.one hlu hu]
    have one := J.one
    have m := J.sum
    have h₁ : outerCut a s l < outerCut a s u := by unfold outerCut; split_ifs <;> omega
    have h₂ : outerCut a s u ≤ n := by unfold outerCut; split_ifs <;> omega
    by_cases hij : i = j
    · subst j
      simp [h,diagonal_geo,outer_mem J]
    rw [edge_geo h₁ h₂ hij]
    simp only [outer_mem J]
    by_cases both : i ∈ run n a s ∧ j ∈ run n a s
    · rw [show h = (phase r (J.out i) (J.out i))⁻¹ from ite_eq_left ⟨hij,both⟩,
        MonoidHom.inv_apply,diagonal_geo,J.out_same both.1 both.2]
      simp only [and_self]
      split <;> simp
    rw [show h = phase r (J.out i) (J.out j) from ite_eq_right (fun a => both a.2),
      edge_geo hlu hu (J.out_ne hij both)]
  have q := DFunLike.congr_fun e g
  rw [MonoidHom.comp_apply] at q
  rw [q]
  unfold h
  split <;> rfl


theorem inner_phase (i j : Fin n) (g : Twisted s r) :
    phase r i j (innerHom r J.sum J.mark g) =
      if i ∈ run n a s ∧ j ∈ run n a s then phase r (J.into i) (J.into j) g else 1 := by
  let h : Twisted s r →* Phase r := if i ∈ run n a s ∧ j ∈ run n a s then
    phase r (J.into i) (J.into j) else 1
  have e : (phase r i j).comp (innerHom r J.sum J.mark) = h := by
    apply MonoidHom.eq_of_eqOn_dense geo_generate
    rintro _ ⟨l,u,hlu,hu,rfl⟩
    rw [MonoidHom.comp_apply,inner_geo J.sum J.mark hlu hu]
    have ha := J.mark
    have m := J.sum
    by_cases hij : i = j
    · subst j
      by_cases hi : i ∈ run n a s <;> simp [h,diagonal_geo,inner_mem J hu,hi]
    rw [edge_geo (by omega) (by omega) hij]
    simp only [inner_mem J hu]
    by_cases both : i ∈ run n a s ∧ j ∈ run n a s
    · rw [show h = phase r (J.into i) (J.into j) from ite_eq_left both,
        edge_geo hlu hu (J.into_ne hij both.1 both.2)]
      simp [both.1,both.2]
    rw [show h = 1 from ite_eq_right both,ite_eq_right (fun b => both ⟨b.1.1,b.2.1⟩)]
    rfl
  have q := DFunLike.congr_fun e g
  rw [MonoidHom.comp_apply] at q
  rw [q]
  unfold h
  split <;> rfl

def joinMotion (g : Twisted t r) (h : Twisted s r) : Twisted n r :=
  clutchHom r J.sum J.mark J.one (g,h)

theorem inside_edge {i j : Fin n} (hij : i ≠ j) (hi : i ∈ run n a s) (hj : j ∈ run n a s)
    (g : Twisted t r) (h : Twisted s r) :
    phase r i j (joinMotion J g h) =
      (phase r ⟨a,J.mark⟩ ⟨a,J.mark⟩ g)⁻¹ * phase r (J.into i) (J.into j) h := by
  rw [joinMotion,clutchHom_mk,map_mul,outer_phase J,inner_phase J,ite_eq_left ⟨hij,hi,hj⟩,
    ite_eq_left ⟨hi,hj⟩,show J.out i = ⟨a,J.mark⟩ from Fin.ext (J.out_run hi)]

theorem outside_edge {i j : Fin n} (hij : ¬ (i ∈ run n a s ∧ j ∈ run n a s))
    (g : Twisted t r) (h : Twisted s r) :
    phase r i j (joinMotion J g h) = phase r (J.out i) (J.out j) g := by
  rw [joinMotion,clutchHom_mk,map_mul,outer_phase J,inner_phase J,ite_eq_right hij,
    ite_eq_right (fun b => hij b.2),mul_one]

theorem inside_frame {i : Fin n} (hi : i ∈ run n a s) (g : Twisted t r) (h : Twisted s r) :
    phase r i i (joinMotion J g h) =
      phase r ⟨a,J.mark⟩ ⟨a,J.mark⟩ g * phase r (J.into i) (J.into i) h := by
  rw [joinMotion,clutchHom_mk,map_mul,outer_phase J,inner_phase J,ite_eq_right (fun b => b.1 rfl),
    ite_eq_left ⟨hi,hi⟩,show J.out i = ⟨a,J.mark⟩ from Fin.ext (J.out_run hi)]

end LeanK6.Divisibility.Moduli
end
