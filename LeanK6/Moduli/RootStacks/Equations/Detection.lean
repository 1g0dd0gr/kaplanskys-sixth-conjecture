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

public import LeanK6.Moduli.RootStacks.Equations.Coarse
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.Localization.Away.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 4800

namespace LeanK6.Divisibility.RootAlgebra
open Algebraic MvPolynomial
open scoped Classical
open Moduli Moduli.Tree
variable {m r : ℕ} {T : Tree m}
variable {R S : Type} [CommRing R] [CommRing S]

structure Detected (R : Type) [CommRing R] : Prop where
  zero : ∀ a : R, (∀ f : R →+* ℂ, f a = 0) → a = 0
  radical : ∀ a b : R, (∀ f : R →+* ℂ, f b = 0 → f a = 0) → ∃ n : ℕ, b ∣ a ^ n

namespace Detected

theorem equal (h : Detected R) {a b : R} (e : ∀ f : R →+* ℂ, f a = f b) : a = b :=
  sub_eq_zero.mp (h.zero _ fun f => by rw [map_sub,e f,sub_self])

theorem unit (h : Detected R) {a : R} (e : ∀ f : R →+* ℂ, IsUnit (f a)) : IsUnit a := by
  obtain ⟨n,hn⟩ := h.radical 1 a (fun f g => ((e f).ne_zero g).elim)
  rw [one_pow] at hn
  exact isUnit_of_dvd_one hn

theorem polynomial (I : Type) [Fintype I] : Detected (MvPolynomial I ℂ) where
  zero a e := MvPolynomial.funext fun x => by
    rw [map_zero]
    exact e (eval x)
  radical a b e := by
    have h : a ∈ (Ideal.span {b}).radical := by
      rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
      exact mem_vanishingIdeal_iff.mpr fun x hx => e (aeval x).toRingHom
        ((mem_zeroLocus_iff.mp hx) b (Ideal.subset_span (Set.mem_singleton b)))
    exact ⟨h.choose,Ideal.mem_span_singleton.mp h.choose_spec⟩

open IsLocalization.Away

theorem shrink (h : Detected R) (t : R) [Algebra R S] [IsLocalization.Away t S] :
    Detected S where
  zero x e := by
    obtain ⟨i,a,ha⟩ := surj t x
    have h0 : a * t = 0 := h.zero _ fun f => by
      rw [map_mul]
      by_cases z : f t = 0
      · rw [z,mul_zero]
      let g : S →+* ℂ := lift t (isUnit_iff_ne_zero.mpr z)
      have l : g (algebraMap R S a) = f a := lift_eq _ _ _
      rw [← l,← ha,map_mul,e g,zero_mul,zero_mul]
    have u := algebraMap_isUnit (S := S) t
    have v := congrArg (algebraMap R S) h0
    rw [map_mul,← ha,map_zero,mul_assoc] at v
    exact ((u.pow i).mul u).mul_left_injective (v.trans (zero_mul _).symm)
  radical x y e := by
    obtain ⟨i,a,ha⟩ := surj t x
    obtain ⟨j,b,hb⟩ := surj t y
    have H (f : R →+* ℂ) (z : f b = 0) : f (a*t) = 0 := by
      rw [map_mul]
      by_cases k : f t = 0
      · rw [k,mul_zero]
      let g : S →+* ℂ := lift t (isUnit_iff_ne_zero.mpr k)
      have l (w : R) : g (algebraMap R S w) = f w := lift_eq _ _ _
      rw [← l,← hb,map_mul] at z
      have gy := (mul_eq_zero.mp z).resolve_right
        (((algebraMap_pow_isUnit (S := S) t j).map g).ne_zero)
      rw [← l,← ha,map_mul,e g gy,zero_mul,zero_mul]
    obtain ⟨n,d⟩ := h.radical _ _ H
    have w := map_dvd (algebraMap R S) d
    have u := algebraMap_isUnit (S := S) t
    rw [← hb,map_pow,map_mul,← ha,mul_assoc,mul_pow,(u.pow j).mul_right_dvd,
      (((u.pow i).mul u).pow n).dvd_mul_right] at w
    exact ⟨n,w⟩

end Detected

end LeanK6.Divisibility.RootAlgebra
end
