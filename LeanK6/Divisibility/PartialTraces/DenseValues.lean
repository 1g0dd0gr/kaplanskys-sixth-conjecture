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

public import LeanK6.Divisibility.PartialTraces.PartialTrace
public import LeanK6.Algebra.FieldTransport

@[expose] public section

/-!
# Dense scalings on algebraically closed valued fields

For an additive valuation normalized at a prime p, Bézout's identity
determines the valuations of positive integers. Multiplicativity and the
ultrametric inequality descend to the finite part. In characteristic zero,
integer powers and roots of p realize every rational value over an
algebraically closed field. This gives density for ℚ̅_p and its normalized
algebraically closed extensions.
-/

noncomputable section
namespace LeanK6.PartialTrace

open LeanK6.TracePairing LeanK6.GroundField

variable {K : Type*} [Field K] {p : ℕ} {v : K → ℝ}

section FromValuation

/-- Extract the finite part of any additive valuation. The value at 0
is immaterial when using the lower-bound predicate. -/
def finitePart (w : AddValuation K (WithTop ℝ)) (x : K) : ℝ := (w x).untopD 0

variable (w : AddValuation K (WithTop ℝ))

private theorem finitePart_coe {x : K} (hx : x ≠ 0) :
    (finitePart w x : WithTop ℝ) = w x := by
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp (w.ne_top_iff.mpr hx)
  rw [finitePart, ← hr, WithTop.untopD_coe]

theorem atLeast_finitePart_iff (x : K) (c : ℝ) :
    AtLeast (finitePart w) c x ↔ (c : WithTop ℝ) ≤ w x := by
  by_cases hx : x = 0
  · simp [hx, AtLeast, w.map_zero]
  rw [← finitePart_coe w hx, WithTop.coe_le_coe]
  simp [AtLeast, hx]

theorem nonarch_finitePart : Nonarch (finitePart w) := by
  intro c x y hx hy
  rw [atLeast_finitePart_iff] at hx hy ⊢
  exact (le_min hx hy).trans (w.map_add x y)

private theorem nat_nonnegative (n : ℕ) : 0 ≤ w (n : K) := by
  induction n with
  | zero => rw [Nat.cast_zero, w.map_zero]; exact le_top
  | succ n ih =>
    rw [Nat.cast_succ]
    exact (le_min ih (ge_of_eq w.map_one)).trans (w.map_add _ _)

private theorem integer_nonnegative (a : ℤ) : 0 ≤ w (a : K) := by
  cases a with
  | ofNat n => simpa using nat_nonnegative w n
  | negSucc n =>
    rw [Int.cast_negSucc, w.map_neg]
    exact nat_nonnegative w _

private theorem coprime_zero {n : ℕ} (hp : p.Coprime n) (hw : w (p : K) = 1) :
    w (n : K) = 0 := by
  obtain ⟨a,b,hab⟩ := hp.isCoprime
  have he : (a : K) * (p : K) + (b : K) * (n : K) = 1 := by
    simpa using congrArg (fun z : ℤ => (z : K)) hab
  have hf := w.map_add ((a : K) * (p : K)) ((b : K) * (n : K))
  rw [he, w.map_one, w.map_mul, w.map_mul, hw] at hf
  have ha : 0 < w (a : K) + 1 :=
    zero_lt_one.trans_le (le_add_of_nonneg_left (integer_nonnegative w a))
  have hb := (min_le_iff.mp hf).resolve_left ha.not_ge
  exact le_antisymm ((le_add_of_nonneg_left (integer_nonnegative w b)).trans hb)
    (nat_nonnegative w n)

/-- Normalization at p determines the values of all positive integers in every valued
overfield. -/
theorem normalized_finitePart (hp : p.Prime) (hw : w (p : K) = 1) :
    NormalizedAt p (finitePart w) where
  mul x y hx hy := by
    apply WithTop.coe_eq_coe.mp
    rw [WithTop.coe_add, finitePart_coe w hx, finitePart_coe w hy,
      finitePart_coe w (mul_ne_zero hx hy), w.map_mul]
  nat n hn := by
    let m := n / p ^ n.factorization p
    have hcop : p.Coprime m := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp hn)
    have hd : p ^ n.factorization p ∣ n := Nat.ordProj_dvd n p
    have he : (n : K) = (p : K) ^ n.factorization p * (m : K) := by
      simpa only [Nat.cast_mul, Nat.cast_pow, m] using
        congrArg (fun z : ℕ => (z : K)) (Nat.mul_div_cancel' hd).symm
    unfold finitePart
    rw [he, w.map_mul, w.map_pow, hw, coprime_zero w hcop hw, add_zero,
      ← WithTop.coe_one, ← WithTop.coe_nsmul, WithTop.untopD_coe, nsmul_eq_mul, mul_one]

end FromValuation

/-- A normalized prime in characteristic zero is a nonzero scalar of value 1. -/
theorem valuation_prime [CharZero K] (hp : p.Prime) (hv : NormalizedAt p v) :
    v (p : K) = 1 := by
  rw [hv.nat p hp.ne_zero, hp.factorization_self, Nat.cast_one]

private theorem integer_values (hv : NormalizedAt p v) {a : K}
    (ha : a ≠ 0) (ha1 : v a = 1) (k : ℤ) : ∃ y : K, y ≠ 0 ∧ v y = (k : ℝ) := by
  cases k with
  | ofNat n =>
    refine ⟨a ^ n, pow_ne_zero n ha, ?_⟩
    simp [hv.pow ha, ha1]
  | negSucc n =>
    refine ⟨(a ^ (n+1))⁻¹, inv_ne_zero (pow_ne_zero _ ha), ?_⟩
    rw [val_inv_pow hv _ ha, ha1, nsmul_eq_mul, mul_one]
    simp

variable [IsAlgClosed K]

/-- In an algebraically closed valued field with such a scalar, every rational number
occurs as a value. -/
theorem rational_values (hv : NormalizedAt p v) {a : K}
    (ha : a ≠ 0) (ha1 : v a = 1) (q : ℚ) : ∃ x : K, x ≠ 0 ∧ v x = (q : ℝ) := by
  obtain ⟨y, hy, hyq⟩ := integer_values hv ha ha1 q.num
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq y q.den_pos
  have hne : x ≠ 0 := by
    intro h
    rw [h, zero_pow q.den_pos.ne'] at hx
    exact hy hx.symm
  refine ⟨x, hne, ?_⟩
  rw [Rat.cast_def, eq_div_iff (Nat.cast_ne_zero.mpr q.den_pos.ne'),
    mul_comm, ← hv.pow hne, hx, hyq]

/-- Normalization and algebraic closedness imply the density required for the partial
trace estimate. -/
theorem dense_of_normalized [CharZero K] (hp : p.Prime) (hv : NormalizedAt p v) :
    DenseScalings v := by
  intro t ε hε
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (sub_lt_self t hε)
  obtain ⟨x, hx, hvx⟩ := rational_values hv (Nat.cast_ne_zero.mpr hp.ne_zero)
    (valuation_prime hp hv) q
  exact ⟨x, hx, hvx.trans_le hq'.le, by rw [hvx]; exact (sub_lt_iff_lt_add.mp hq).le⟩

/-- The concrete valuation of the p-adic algebraic closure therefore
supplies the scalings of §7.1. -/
theorem local_dense (p : ℕ) [hp : Fact p.Prime] : DenseScalings (finiteValue p) :=
  dense_of_normalized hp.out (finiteValue_normalized p)

/-- The hypothesis of the finite-stage estimate follows for any
algebraically closed overfield normalized at p. -/
theorem dense_finitePart [CharZero K] (w : AddValuation K (WithTop ℝ))
    (hp : p.Prime) (hw : w (p : K) = 1) : DenseScalings (finitePart w) :=
  dense_of_normalized hp (normalized_finitePart w hp hw)

variable {X B W : Type*} [Fintype B] [DecidableEq B]
variable [Fintype X] [DecidableEq X] [Fintype W] [DecidableEq W]

/-- Specialization to the partial trace estimate under the norm rules, scalar lifting and
a uniform lower bound. -/
theorem integral_of_valued_stages [CharZero K] (w : AddValuation K (WithTop ℝ))
    (hp : p.Prime) (hw : w (p : K) = 1)
    (L : X → Matrix B B K) (P : Matrix B W K) (i : Matrix W B K) (hi : P * i = 1)
    (sR : (X → K) → Value) (S : Stages L P i (finitePart w) sR)
    (hb : ∃ c : ℝ, ∀ n, (c : Value) ≤ S.sA n (presented L P i)) :
    0 ≤ sR (ptr L) :=
  integral_of_bounded_stages L P i hi (normalized_finitePart w hp hw)
    (dense_finitePart w hp hw) sR S hb

end LeanK6.PartialTrace
