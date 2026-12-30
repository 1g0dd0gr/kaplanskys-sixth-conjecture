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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Ring

/-! # The simple scalar action on trivalent bases

Restricting the common regular object to the left and to the right gives
the two dimension identities below. They supply a normalization that
meets every scalar orbit and kills its infinitesimal directions.
-/
@[expose] public section
noncomputable section
namespace LeanK6.Rigidity

abbrev Label (S : Type*) := S × S × S

structure Rules (S : Type*) [Fintype S] where
  d : S → ℕ
  n : Label S → ℕ
  pos : ∀ a, 0 < d a
  tensor : ∀ a b, ∑ c, n (a,b,c) * d c = d a * d b
  dual : ∀ a c, ∑ b, n (a,b,c) * d b = d a * d c

namespace Rules
variable {S : Type*} [Fintype S] (F : Rules S)

def w (a b c : S) := F.n (a,b,c) * F.d b * F.d c
def mass := ∑ a, F.d a ^ 2
def degree (a : S) := F.d a * F.mass

theorem degree_pos (a : S) : 0 < F.degree a :=
  Nat.mul_pos (F.pos a) (Finset.sum_pos' (fun _ _ => Nat.zero_le _)
    ⟨a,Finset.mem_univ a,pow_pos (F.pos a) 2⟩)

theorem out_weight (a b : S) : ∑ c, F.w a b c = F.d a * F.d b ^ 2 := by
  unfold w
  simp_rw [mul_right_comm _ (F.d b),← Finset.sum_mul,F.tensor]
  ring

theorem in_weight (a c : S) : ∑ b, F.w a b c = F.d a * F.d c ^ 2 := by
  unfold w
  rw [← Finset.sum_mul,F.dual]
  ring

theorem weight (a : S) : ∑ b, ∑ c, F.w a b c = F.degree a := by
  simp only [F.out_weight,degree,mass,Finset.mul_sum]

theorem has_output (a b : S) : ∃ c, 0 < F.n (a,b,c) := by
  by_contra! h
  have hz := F.tensor a b
  simp only [fun c => Nat.eq_zero_of_le_zero (h c),zero_mul,Finset.sum_const_zero] at hz
  exact (Nat.mul_pos (F.pos a) (F.pos b)).ne hz

/-- Every scalar can be adjusted independently, with a bounded
finite ambiguity. -/
@[to_additive weighted_add]
theorem weighted_mul {G : Type*} [CommGroup G] (z : S → G) (a : S) :
    (∏ b, ∏ c, (z a * z b / z c) ^ (F.w a b c)) = z a ^ (F.degree a) := by
  simp only [div_pow,mul_pow,Finset.prod_div_distrib,Finset.prod_mul_distrib]
  have h1 : (∏ b, ∏ c, z a ^ (F.w a b c)) = z a ^ (F.degree a) := by
    simp only [Finset.prod_pow_eq_pow_sum,F.weight]
  have h2 : (∏ b, ∏ c, z b ^ (F.w a b c)) = ∏ b, ∏ c, z c ^ (F.w a b c) := by
    rw [Finset.prod_comm (f := fun b c => z c ^ F.w a b c)]
    simp only [Finset.prod_pow_eq_pow_sum,F.in_weight,F.out_weight]
  rw [h1,h2,mul_div_cancel_right]

end Rules
end LeanK6.Rigidity
