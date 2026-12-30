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

public import LeanK6.Algebra.Antipode.Compression
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

/-!
# A finite companion system and the partial trace bound

Matrix convention: the coefficient at a basis input x is an endomorphism
L x of B. The ordered iterate is evaluated on words by multiplying the
corresponding endomorphisms on the left. The companion has m=n+1 levels.
-/

namespace LeanK6.PartialTrace
open Matrix LeanK6.TracePairing

variable {K X B W : Type*} [Field K] [Fintype B] [DecidableEq B]

/-- Ordered action of a word, including the empty word. -/
def run (L : X → Matrix B B K) : {n : ℕ} → (Fin n → X) → Matrix B B K
  | 0, _ => 1
  | _ + 1, xs => L (xs 0) * run L (Fin.tail xs)

theorem run_cons (L : X → Matrix B B K) {n : ℕ} (x : X) (xs : Fin n → X) :
    run L (Fin.cons x xs) = L x * run L xs := by
  simp only [run, Fin.cons_zero, Fin.tail_cons]

/-- The direct sum of X^j W for 0 ≤ j ≤ n in basis coordinates. -/
abbrev State (X W : Type*) (n : ℕ) :=
  Σ j : Fin (n + 1), (Fin j.val → X) × W

def root (X W : Type*) (n : ℕ) : W ↪ State X W n where
  toFun w := ⟨0, Fin.elim0, w⟩
  inj' := by intro a b h; exact congrArg (fun s : State X W n => s.2.2) h

def next {n : ℕ} (x : X) (s : State X W n) (h : s.1.val < n) :
    State X W n :=
  ⟨⟨s.1.val+1,Nat.succ_lt_succ h⟩, Fin.cons x s.2.1, s.2.2⟩

variable (L : X → Matrix B B K) (p : Matrix B W K) (i : Matrix W B K)

/-- The iterate with a fixed presentation W of B. -/
def presented {m : ℕ} (xs : Fin m → X) : Matrix W W K :=
  i * run L xs * p

/-- The quotient q at level j has the factor λ^{-j}. -/
def quotient (n : ℕ) (lam : K) : Matrix B (State X W n) K :=
  Matrix.of fun b s => (lam ^ s.1.val)⁻¹ * (run L s.2.1 * p) b s.2.2

variable [DecidableEq X] [DecidableEq W] [Fintype W]

/-- M acts by the scaled word shift on the first n levels and returns to
the empty-word summand by the scaled iterate on the last level. -/
def companion (n : ℕ) (lam : K) (x : X) :
    Matrix (State X W n) (State X W n) K :=
  Matrix.of fun y s =>
    if h : s.1.val < n then
      if y = next x s h then lam else 0
    else
      (lam ^ n)⁻¹ *
        (incl (root X W n) K * presented L p i (Fin.cons x s.2.1)) y s.2.2

variable [Fintype X]

theorem quotient_root (n : ℕ) (lam : K) :
    quotient L p n lam * incl (root X W n) K = p := by
  ext b w
  rw [Matrix.mul_apply, Fintype.sum_eq_single (root X W n w)]
  · simp [incl, quotient, root, run]
  · intro j hj; simp [incl, hj]

theorem quotient_section (hi : p * i = 1) (n : ℕ) (lam : K) :
    quotient L p n lam * (incl (root X W n) K * i) = 1 := by
  rw [← Matrix.mul_assoc, quotient_root, hi]

theorem companion_equation (hi : p * i = 1) (n : ℕ) {lam : K} (hl : lam ≠ 0)
    (x : X) : quotient L p n lam * companion L p i n lam x =
      L x * quotient L p n lam := by
  let q := quotient L p n lam
  ext b s
  have right : (L x * q) b s =
      (lam ^ s.1.val)⁻¹ * (L x * (run L s.2.1 * p)) b s.2.2 := by
    simp only [Matrix.mul_apply, q, quotient, Matrix.of_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    apply Finset.sum_congr rfl
    intro k _
    exact mul_left_comm _ _ _
  rw [right]
  by_cases h : s.1.val < n
  · change (∑ z, q b z * companion L p i n lam x z s) = _
    rw [Fintype.sum_eq_single (next x s h)]
    · simp only [companion, Matrix.of_apply, dite_eq_left h, eq_self, ite_true,
        q, quotient, next, run_cons, Matrix.mul_assoc, pow_succ]
      field_simp
    · intro z hz
      simp [companion, h, hz]
  · have ht : s.1.val = n := le_antisymm (Nat.le_of_lt_succ s.1.isLt) (le_of_not_gt h)
    let Y := incl (root X W n) K * presented L p i (Fin.cons x s.2.1)
    have left : (q * companion L p i n lam x) b s =
        (lam ^ n)⁻¹ * (q * Y) b s.2.2 := by
      rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      simp only [companion, Matrix.of_apply, dite_eq_right h, Y]
      exact mul_left_comm _ _ _
    rw [left]
    have cancel : q * Y = L x * (run L s.2.1 * p) := by
      unfold q Y presented
      rw [← Matrix.mul_assoc, quotient_root, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        hi, Matrix.one_mul, run_cons, Matrix.mul_assoc]
    rw [cancel, congrArg (fun k : ℕ => lam ^ k) ht]

/-- The unscaled shift, zero on the last summand. -/
def shift (X W : Type*) [DecidableEq X] [DecidableEq W]
    (K : Type*) [Field K] (n : ℕ) (x : X) :
    Matrix (State X W n) (State X W n) K :=
  Matrix.of fun y s =>
    if h : s.1.val < n then
      if y = next x s h then 1 else 0
    else 0

def full {n : ℕ} (s : State X W n) (h : ¬ s.1.val < n) :
    Fin n → X :=
  let e : s.1.val = n := le_antisymm (Nat.le_of_lt_succ s.1.isLt) (le_of_not_gt h)
  fun j => s.2.1 (Fin.cast e.symm j)

omit [DecidableEq X] [Fintype X] in
private theorem run_transport {j n : ℕ} (xs : Fin j → X) (e : j = n) (x : X) :
    run L (Fin.cons x (fun k : Fin n => xs (Fin.cast e.symm k))) =
      run L (Fin.cons x xs) := by
  subst n
  rfl

/-- The terminal block applies the length-(n+1) operator A to the last summand and returns
to the first. -/
def terminal {n : ℕ} (A : (Fin (n+1) → X) → Matrix W W K) (x : X) :
    Matrix (State X W n) (State X W n) K :=
  Matrix.of fun y s =>
    if h : s.1.val < n then 0 else
      (incl (root X W n) K * A (Fin.cons x (full s h))) y s.2.2

omit [Fintype X] in
theorem companion_split (n : ℕ) (lam : K) :
    companion L p i n lam =
      lam • shift X W K n +
      (lam ^ n)⁻¹ • terminal (presented L p i (m := n+1)) := by
  funext x
  ext y s
  simp only [Pi.add_apply, Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, companion, shift, terminal, Matrix.of_apply]
  by_cases h : s.1.val < n
  · simp [h]
  · simp only [dite_eq_right h, mul_zero, zero_add]
    unfold presented full
    rw [run_transport L s.2.1 (le_antisymm (Nat.le_of_lt_succ s.1.isLt) (le_of_not_gt h))]

end LeanK6.PartialTrace
