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

public import LeanK6.Algebra.Antipode.AntipodeCoproduct
public import Mathlib.RingTheory.Artinian.Ring

@[expose] public section

/-!
# §3.2: regular trace and the Jacobson radical

For any finite-dimensional associative algebra over a characteristic-zero
field we prove the radical assertion using stable images and the trace of
an idempotent. No splitting field or decomposition into matrix rings is
needed. 
-/
noncomputable section
open Module
namespace LeanK6.RegularTrace

variable (k : Type*) {A : Type*} [Field k] [Ring A] [Algebra k A] [Module.Finite k A]

include k in
/-- A non-nilpotent element has a nonzero idempotent in its principal
left ideal. The algebra need not be commutative. -/
theorem idempotent_in_left_ideal (a : A) (h : ¬ IsNilpotent a) :
    ∃ u : A, u * a ≠ 0 ∧ (u * a) * (u * a) = u * a := by
  let L : Module.End k A := LinearMap.mulLeft k a
  let R : Module.End k A := LinearMap.mulRight k a
  have hL (n : ℕ) (v : A) : (L ^ n) v = a^n * v := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ' a, Module.End.mul_apply, ih]
      exact (mul_assoc _ _ _).symm
  have hR (n : ℕ) (v : A) : (R ^ n) v = v * a^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ' R, pow_succ a, Module.End.mul_apply, ih]
      exact mul_assoc _ _ _
  obtain ⟨j,hj⟩ := Filter.eventually_atTop.mp
    (L.eventually_iInf_range_pow_eq.and R.eventually_iInf_range_pow_eq)
  let n := j+1
  have hjn : j ≤ n := Nat.le_succ _
  have hj2 : j ≤ n+n := hjn.trans (Nat.le_add_right _ _)
  have hr : a^n ∈ LinearMap.range (R^(n+n)) := by
    rw [← (hj _ hj2).2, (hj _ hjn).2]
    exact ⟨1, by rw [hR,one_mul]⟩
  have hl : a^n ∈ LinearMap.range (L^(n+n)) := by
    rw [← (hj _ hj2).1, (hj _ hjn).1]
    exact ⟨1, by rw [hL,mul_one]⟩
  obtain ⟨s,hs⟩ := hr
  obtain ⟨t,ht⟩ := hl
  rw [hR, pow_add] at hs
  rw [hL, pow_add] at ht
  have hs' : a^n * (s * a^n) = a^n := by
    calc
      _ = a^n * (s * (a^n * a^n * t)) := by rw [ht]
      _ = a^n := by rw [← mul_assoc s,hs,← mul_assoc,ht]
  refine ⟨s * a^j, ?_⟩
  rw [mul_assoc,← pow_succ]
  change s * a^n ≠ 0 ∧ (s * a^n) * (s * a^n) = s * a^n
  refine ⟨fun he => h ⟨n, ?_⟩,by rw [mul_assoc s, hs']⟩
  simpa only [he,mul_zero] using hs'.symm

variable [CharZero k]

theorem reg_idempotent_ne_zero (e : A) (hne : e ≠ 0) (he : e * e = e) :
    reg k A e ≠ 0 := by
  let f : Module.End k A := Algebra.lmul k A e
  have hu : f 1 = e := mul_one _
  haveI : Nontrivial (LinearMap.range f) :=
    ⟨⟨⟨e,1,hu⟩,0,fun h => hne (congrArg Subtype.val h)⟩⟩
  have hid : f.rangeRestrict.comp (LinearMap.range f).subtype = LinearMap.id := by
    ext ⟨v,w,hw⟩
    subst v
    change e * (e * w) = e * w
    rw [← mul_assoc,he]
  change LinearMap.trace k A ((LinearMap.range f).subtype.comp f.rangeRestrict) ≠ 0
  rw [LinearMap.trace_comp_comm',hid,LinearMap.trace_id]
  exact Nat.cast_ne_zero.mpr (finrank_pos_iff.mpr inferInstance).ne'

/-- The ordinary Jacobson radical is exactly the right radical of the
regular trace form. -/
theorem jacobson_iff_reg (x : A) :
    x ∈ Ring.jacobson A ↔ ∀ y : A, reg k A (y * x) = 0 := by
  rw [← Ideal.jacobson_bot]
  constructor
  · intro hx y
    haveI : IsArtinianRing A := IsArtinianRing.of_finite k A
    obtain ⟨n,hn⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := A)
    have hn' : IsNilpotent (y*x) := by
      refine ⟨n,?_⟩
      have hm := Ideal.pow_mem_pow (Ideal.mul_mem_left _ y hx) n
      rw [hn] at hm
      exact hm
    exact (LinearMap.isNilpotent_trace_of_isNilpotent (hn'.map (Algebra.lmul k A))).eq_zero
  · intro hx
    apply Ideal.mem_jacobson_iff.mpr
    intro y
    have hnil : IsNilpotent (y*x) := by
      by_contra h
      obtain ⟨u,hu,he⟩ := idempotent_in_left_ideal k _ h
      exact reg_idempotent_ne_zero k _ hu he (by rw [← mul_assoc]; exact hx _)
    obtain ⟨z,hz⟩ := hnil.isUnit_one_add.exists_left_inv
    refine ⟨z,?_⟩
    change z * y * x + z - 1 = 0
    rw [mul_add,mul_one,add_comm,← mul_assoc] at hz
    exact sub_eq_zero.mpr hz


end LeanK6.RegularTrace
