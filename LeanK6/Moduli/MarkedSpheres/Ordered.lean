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

public import LeanK6.Moduli.MarkedSpheres.Orbit

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open LeanK6.PeriodMaps.Spheres
open Topology Filter Finset
open scoped Classical
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open LeanK6.PeriodMaps.Sphere.Geo

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}

abbrev erase (m : ℕ) := QuotientGroup.mk' (ordered m)

theorem erase_edge (σ : Perm m) (a : Edge m) :
    erase m (positive (σ * a.s)) = erase m (positive σ) * erase m (gen m a.i) := by
  by_cases h : desc σ a
  · have sq : erase m (gen m a.i) * erase m (gen m a.i) = 1 := by
      rw [← pow_two,← map_pow]
      exact (QuotientGroup.eq_one_iff _).mpr (gen_sq _)
    rw [positive.rule _ a h,map_mul,mul_assoc,sq,mul_one]
  have g : desc (σ * a.s) a := by
    change ¬ σ a.r < σ a.l at h
    change _ < _
    rw [Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,a.s_r,a.s_l]
    exact lt_of_le_of_ne (not_lt.mp h) (σ.injective.ne a.lt.ne)
  rw [positive.rule _ a g,mul_assoc,a.s_mul_s,mul_one,map_mul]

theorem erase_positions (b : Disk m) (σ : Perm m) :
    erase m (positive (σ * positions m b)) = erase m (positive σ) * erase m b := by
  induction b using disk_induction generalizing σ with
  | one => simp
  | atom i =>
    by_cases h : i+1 < m
    · rw [edge_project ⟨i,h⟩]
      exact erase_edge σ ⟨i,h⟩
    rw [(relations m).small i (by omega),map_one,mul_one,map_one,mul_one]
  | mul g k hg hk => rw [map_mul,← mul_assoc,hk,hg,map_mul,mul_assoc]
  | inv g hg =>
    have e := hg (σ * (positions m g)⁻¹)
    rw [inv_mul_cancel_right] at e
    rw [map_inv,map_inv,e,mul_inv_cancel_right]

theorem ordered_of_positions {b : Disk m} (h : positions m b = 1) : b ∈ ordered m := by
  have e := erase_positions b 1
  rw [h,one_mul,positive.one,map_one,one_mul] at e
  exact (QuotientGroup.eq_one_iff _).mp e.symm

variable [NeZero r]

theorem still_ordered {b : Disk m} (h : b ∈ still m r) (u : Roots m r) : b ∈ ordered m := by
  have e := u.rank_smul b
  rw [mem_still.mp h u] at e
  exact ordered_of_positions (mul_eq_right.mp e.symm)

theorem phases_still {x : Motion m} (h : phases r m x = 1) : x.1.val ∈ still m r := by
  refine mem_still.mpr fun u => Roots.ext fun i j => ?_
  rw [phases_w,h]
  exact one_mul _

theorem still_phases {b : Disk m} (h : b ∈ still m r) (hb : b ∈ ordered m) (u : Roots m r) :
    phases r m (⟨b,hb⟩,1) = 1 := by
  let x : Motion m := (⟨b,hb⟩,1)
  refine gauge_ext fun i j => ?_
  by_cases hij : i = j
  · change turn r ^ exponent x i j = 1
    rw [exponent,ite_eq_left hij]
    change turn r ^ (2 * (0 : ℤ)) = 1
    rw [mul_zero,zpow_zero]
  have e := phases_w u x i j
  rw [show x.1.val = b from rfl,mem_still.mp h] at e
  exact Units.ext (mul_right_cancel₀ (u.ne i j hij) (e.symm.trans (one_mul _).symm))

theorem turn_kernel (n : ℤ) (h : turn r ^ (2*n) = 1) : (r : ℤ) ∣ n := by
  have H : (Complex.exp (2 * Real.pi * Complex.I / r)) ^ n = 1 := by
    have e := congrArg Units.val h
    rw [zpow_mul,Units.val_zpow_eq_zpow_val,Units.val_one] at e
    have t : ((turn r ^ (2 : ℤ) : ℂˣ) : ℂ) = Complex.exp (2 * Real.pi * Complex.I / r) := by
      rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl,zpow_natCast,
        Units.val_pow_eq_pow_val,turn,Units.val_mk0,← Complex.exp_natCast_mul]
      congr 1
      push_cast
      ring
    rwa [t] at e
  exact ((Complex.isPrimitiveRoot_exp r (NeZero.ne r)).zpow_eq_one_iff_dvd n).mp H

theorem kernel_wind {x : Motion m} (h : phases r m x = 1) :
    ∃ z : Torus.Wind (Fin m), x.2 = z ^ r := by
  have div (i : Fin m) : (r : ℤ) ∣ (x.2 i).toAdd := by
    have e : (phases r m x).val i i = 1 := by rw [h]; rfl
    have t := congrArg Subtype.val e
    change turn r ^ exponent x i i = 1 at t
    rw [exponent,ite_eq_left rfl] at t
    exact turn_kernel _ t
  choose k hk using div
  refine ⟨fun i => Multiplicative.ofAdd (k i),?_⟩
  funext i
  apply Multiplicative.toAdd.injective
  rw [Pi.pow_apply,toAdd_pow,nsmul_eq_mul]
  exact hk i

end LeanK6.Divisibility.Moduli
end
