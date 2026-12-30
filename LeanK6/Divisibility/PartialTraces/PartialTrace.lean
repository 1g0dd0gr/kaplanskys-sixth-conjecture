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

public import LeanK6.Divisibility.PartialTraces.Companion
public import LeanK6.Divisibility.PartialTraces.ScalarLift
public import LeanK6.Divisibility.PrimeValuations.ValuationConclusion

@[expose] public section

/-!
# Finite-stage partial trace estimate (Proposition 7.1)

The two inputs from §§6.1–6.2 are separated: norm rules on the displayed
blocks and scalar lifts for split quotients. No norm is used on B itself.
-/

namespace LeanK6.PartialTrace

open Matrix LeanK6.TracePairing

/-- The comparison also covers the infinite value of a zero map. -/
theorem finite_compare (n : ℕ) (a r : Value)
    (h : ∀ t : ℝ, (n+1) • (t : Value) ≤ a → (t : Value) ≤ r) :
    a ≤ (n+1) • r := by
  induction a using WithTop.recTopCoe with
  | top =>
    induction r using WithTop.recTopCoe with
    | top => rw [succ_nsmul, WithTop.add_top]
    | coe r =>
      have k := WithTop.coe_le_coe.mp (h (r+1) le_top)
      exact False.elim ((lt_add_one r).not_ge k)
  | coe a =>
    let t : ℝ := a / (↑(n+1 : ℕ) : ℝ)
    have he : (n+1) • (t : Value) = (a : Value) := by
      rw [← WithTop.coe_nsmul, nsmul_eq_mul]
      exact congrArg (fun x : ℝ => (x : Value))
        (mul_div_cancel₀ a (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)))
    exact he.ge.trans (nsmul_le_nsmul_right (h t he.le) _)

/-- A uniform lower bound on the input values implies integrality of the
output for which the finite-stage estimates hold. -/
theorem nonnegative_of_bounded (a : ℕ → Value) (r : Value)
    (h : ∀ n, a n ≤ (n+1) • r)
    (hb : ∃ c : ℝ, ∀ n, (c : Value) ≤ a n) :
    0 ≤ r := by
  induction r using WithTop.recTopCoe with
  | top => exact le_top
  | coe r =>
    obtain ⟨c,hc⟩ := hb
    apply WithTop.coe_nonneg.mpr
    by_contra! hr
    obtain ⟨m,hm⟩ := exists_nat_gt ((-c) / (-r))
    have k := (hc m).trans (h m)
    rw [← WithTop.coe_nsmul, WithTop.coe_le_coe, nsmul_eq_mul, Nat.cast_add_one] at k
    have k' := neg_le_neg k
    rw [← mul_neg] at k'
    exact k'.not_gt ((div_lt_iff₀ (neg_pos.mpr hr)).mp (hm.trans (lt_add_one _)))

variable {K : Type*} [Field K] {p₀ : ℕ} {v : K → ℝ}

theorem val_inv_pow (hv : NormalizedAt p₀ v)
    (x : K) (hx : x ≠ 0) (n : ℕ) : v ((x^n)⁻¹) = -(n • v x) := by
  have e := hv.mul _ _ (inv_ne_zero (pow_ne_zero n hx)) (pow_ne_zero n hx)
  have e₁ := hv.mul 1 1 one_ne_zero one_ne_zero
  rw [one_mul] at e₁
  have hz : v 1 = 0 := by
    exact add_left_cancel (e₁.symm.trans (add_zero _).symm)
  rw [inv_mul_cancel₀ (pow_ne_zero n hx), hz, hv.pow hx n] at e
  rw [nsmul_eq_mul]
  exact eq_neg_of_add_eq_zero_left e.symm

variable {X B W : Type*} [Fintype B] [DecidableEq B]
variable [Fintype X] [DecidableEq X] [Fintype W] [DecidableEq W]

/-- For the two displayed blocks only, the structural shift is integral,
the terminal block is obtained by integral inclusion/projection, and the
scaled sum obeys the ultrametric estimate. -/
structure ShiftLaws {A : Type*} [AddCommMonoid A] [Module K A]
    (v : K → ℝ) (s : A → Value) (U D : A) (a : Value) : Prop where
  integral : 0 ≤ s U
  terminal : a ≤ s D
  add : ∀ x y : K, x ≠ 0 → y ≠ 0 →
    min ((v x : Value) + s U) ((v y : Value) + s D) ≤ s (x • U + y • D)

theorem shift_estimate {A : Type*} [AddCommMonoid A] [Module K A]
    (hv : NormalizedAt p₀ v) {s : A → Value} {U D : A} {a : Value}
    (hs : ShiftLaws v s U D a) {lam : K} (hl : lam ≠ 0)
    (n : ℕ) (h : (n+1) • (v lam : Value) ≤ a) :
    (v lam : Value) ≤ s (lam • U + (lam ^ n)⁻¹ • D) := by
  apply le_trans _ (hs.add _ _ hl (inv_ne_zero (pow_ne_zero n hl)))
  apply le_min
  · exact le_add_of_nonneg_right hs.integral
  · apply le_trans _ (add_le_add le_rfl (h.trans hs.terminal))
    rw [val_inv_pow hv lam hl, ← WithTop.coe_nsmul, ← WithTop.coe_add,
      succ_nsmul, neg_add_cancel_left]

/-- The scalar-lifting hypothesis of §6.2 for the canonical quotient of the companion
presentation concerns equivariant maps. The auxiliary norms are fixed independently of
the scaling and the accuracy. -/
def ScalarLiftInput (n : ℕ) (L : X → Matrix B B K)
    (p : Matrix B W K) (G : Aux K X (State X W n)) : Prop :=
  ∀ (lam : K), lam ≠ 0 →
    (∃ j : Matrix (State X W n) B K, quotient L p n lam * j = 1) →
    HasScalarLifts G (quotient L p n lam)

/-- A dense value group suffices for the finite estimate. The field of §5 has value group
ℝ. -/
def DenseScalings (v : K → ℝ) : Prop :=
  ∀ t ε : ℝ, 0 < ε → ∃ x : K, x ≠ 0 ∧ v x ≤ t ∧ t ≤ v x + ε

theorem dense_of_real_values (h : ∀ t : ℝ, ∃ x : K, x ≠ 0 ∧ v x = t) :
    DenseScalings v := by
  intro t ε hε
  obtain ⟨x, hx, rfl⟩ := h t
  exact ⟨x, hx, le_rfl, le_add_of_nonneg_right hε.le⟩

/-- Finite-stage inequality with m=n+1. Compatibility and shift bounds
are the indicated instances of §6.1. The scalar-lift premise is separate.
A dense additive value group permits an arbitrarily close scaling. -/
theorem finite_partial_trace_bound (n : ℕ) (L : X → Matrix B B K)
    (p : Matrix B W K) (i : Matrix W B K) (hi : p * i = 1)
    (hv : NormalizedAt p₀ v) (hdense : DenseScalings v)
    (s : (X → Matrix (State X W n) (State X W n) K) → Value)
    (sA : ((Fin (n+1) → X) → Matrix W W K) → Value)
    (sR : (X → K) → Value) (G : Aux K X (State X W n))
    (hs : ShiftLaws v s (shift X W K n)
      (terminal (presented L p i (m := n+1))) (sA (presented L p i)))
    (hc : ∀ lam : K, lam ≠ 0 → Compatible G (companion L p i n lam)
        L (s (companion L p i n lam)) (sR (ptr L)))
    (hlift : ScalarLiftInput n L p G) :
    sA (presented L p i) ≤ (n+1) • sR (ptr L) := by
  apply finite_compare
  intro t ht
  apply value_le_of_eps
  intro ε hε
  obtain ⟨lam,hl,hlt,happrox⟩ := hdense t ε hε
  have hq := companion_equation L p i hi n hl
  have hsL := hlift lam hl ⟨_, quotient_section L p i hi n lam⟩
  have hsmall : ((v lam : ℝ) : Value) ≤ (t : Value) := WithTop.coe_le_coe.mpr hlt
  have hinit : (t : Value) ≤ (v lam : Value) + (ε : Value) := by
    rw [← WithTop.coe_add]
    exact WithTop.coe_le_coe.mpr happrox
  apply le_trans hinit
  apply add_le_add _ le_rfl
  apply le_trans _ (closure_bound G _ _ _ hq (hc lam hl) hsL)
  rw [companion_split]
  exact shift_estimate hv hs hl n ((nsmul_le_nsmul_right hsmall _).trans ht)

/-- For a single fixed L,p,i and gauge on its partial trace, all companion
presentations, along with the applicable norm laws and scalar lifts. -/
structure Stages (L : X → Matrix B B K) (p : Matrix B W K) (i : Matrix W B K)
    (v : K → ℝ) (sR : (X → K) → Value) where
  s : ∀ n, (X → Matrix (State X W n) (State X W n) K) → Value
  sA : ∀ n : ℕ, ((Fin (n+1) → X) → Matrix W W K) → Value
  aux : ∀ n, Aux K X (State X W n)
  shiftRule : ∀ n, ShiftLaws v (s n) (shift X W K n)
    (terminal (presented L p i (m := n+1))) (sA n (presented L p i))
  compatible : ∀ n lam, lam ≠ 0 → Compatible (aux n) (companion L p i n lam)
    L (s n (companion L p i n lam)) (sR (ptr L))
  lift : ∀ n, ScalarLiftInput n L p (aux n)

/-- The last sentence of Proposition 7.1, with the uniformity in m explicit. -/
theorem integral_of_bounded_stages (L : X → Matrix B B K)
    (p : Matrix B W K) (i : Matrix W B K) (hi : p * i = 1)
    (hv : NormalizedAt p₀ v) (hdense : DenseScalings v)
    (sR : (X → K) → Value) (S : Stages L p i v sR)
    (hb : ∃ c : ℝ, ∀ n, (c : Value) ≤ S.sA n (presented L p i)) :
    0 ≤ sR (ptr L) := by
  apply nonnegative_of_bounded _ _ _ hb
  intro n
  exact finite_partial_trace_bound n L p i hi hv hdense (S.s n) (S.sA n)
    sR (S.aux n) (S.shiftRule n) (S.compatible n) (S.lift n)

end LeanK6.PartialTrace
