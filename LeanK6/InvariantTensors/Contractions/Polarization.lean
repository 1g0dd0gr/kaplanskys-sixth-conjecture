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

public import LeanK6.InvariantTensors.Contractions.Meridian
public import LeanK6.InvariantTensors.Contractions.Digits

@[expose] public section

/-! # Polarization and integral invariant values (§5.3) -/

noncomputable section
namespace LeanK6.IntegralTensors
open LeanK6.TracePairing

variable {p : ℕ} {K : Type*} [Field K] [CharZero K] {v : K → ℝ}

omit [CharZero K] in
theorem multiply_integral {s : ℝ} (hv : NormalizedAt p v) {x a : K}
    (ha : AtLeast v 0 a) (hx : AtLeast v s x) : AtLeast v s (a * x) := by
  by_cases hz : x = 0
  · exact Or.inl (by simp [hz])
  by_cases hn : a = 0
  · exact Or.inl (by simp [hn])
  right
  rw [hv.mul _ _ hn hz]
  exact (hx.resolve_left hz).trans (le_add_of_nonneg_left (ha.resolve_left hn))

/-- A matrix entry obtained by polarizing a homogeneous polynomial:
multiplication by its multinomial coefficient gives an integral number. -/
def PolarEntry (v : K → ℝ) (d r : ℕ) (y : K) : Prop :=
  ∃ L : List ℕ, L.length ≤ d ∧ L.sum ≤ r ∧ AtLeast v 0 ((multinom L : K) * y)

theorem PolarEntry.lower {d r : ℕ} {y : K}
    (h : PolarEntry v d r y) (hv : NormalizedAt p v) :
    AtLeast v (-((d * (Nat.log p r + 1) : ℕ) : ℝ)) y := by
  obtain ⟨L,hd,hr,hi⟩ := h
  by_cases hz : y = 0
  · exact Or.inl hz
  right
  have hc : (multinom L).factorization p ≤ d * (Nat.log p r + 1) :=
    (multinom_cost p L).trans (Nat.mul_le_mul hd (Nat.add_le_add_right (Nat.log_mono_right hr) 1))
  have hn : (multinom L : K) ≠ 0 := Nat.cast_ne_zero.mpr (multinom_pos _).ne'
  have ht := hi.resolve_left (mul_ne_zero hn hz)
  rw [hv.mul _ _ hn hz,hv.nat _ (multinom_pos _).ne'] at ht
  exact (neg_le_neg (Nat.cast_le.mpr hc)).trans (neg_le_iff_add_nonneg.mpr (by rwa [add_comm]))

omit [CharZero K] in
/-- Back substitution preserves the valuation bound on the entries.
The recurrence is lower triangular in reverse lexicographic order. -/
theorem triangular_lower {n : ℕ} {C : ℝ}
    (hv : NormalizedAt p v) (ha : Nonarch v)
    (T : Fin n → Fin n → ℤ) (a y : Fin n → K)
    (hy : ∀ i, AtLeast v C (y i))
    (ht : ∀ i, a i = y i + ∑ j ∈ Finset.Iio i, (T i j : K) * a j) :
    ∀ i, AtLeast v C (a i) := by
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rw [ht i]
    apply ha C _ _ (hy i)
    apply Finset.sum_induction _ (AtLeast v C) (ha C) (Or.inl rfl)
    exact fun j hj => multiply_integral hv (integral_int hv _) (ih j (Finset.mem_Iio.mp hj))

/-- The polarization system for one power. The vectors `a`, `y`, and `Z`
record contraction coefficients, selected matrix entries, and contraction
values, respectively. -/
def PolarSystem (v : K → ℝ) (d r : ℕ) (x : K) : Prop :=
  ∃ (n : ℕ) (T : Fin n → Fin n → ℤ) (a y Z : Fin n → K),
    (∀ i, PolarEntry v d r (y i)) ∧
    (∀ i, a i = y i + ∑ j ∈ Finset.Iio i, (T i j : K) * a j) ∧
    (∀ i, AtLeast v 0 (Z i)) ∧ x = ∑ i, Z i * a i

theorem PolarSystem.lower {d r : ℕ} {x : K} (h : PolarSystem v d r x)
    (hv : NormalizedAt p v) (ha : Nonarch v) :
    AtLeast v (-((d * (Nat.log p r + 1) : ℕ) : ℝ)) x := by
  obtain ⟨n,T,a,y,Z,hy,ht,hZ,rfl⟩ := h
  have hl := triangular_lower hv ha T a y (fun i => (hy i).lower hv) ht
  apply Finset.sum_induction _ (AtLeast v _) (ha _) (Or.inl rfl)
  exact fun j _ => multiply_integral hv (hZ j) (hl j)


/-- Elementary inequalities give the required sublinearity along m = p^(2k). -/
theorem beats_log (hp : p.Prime) (d D : ℕ) {t : ℝ} (ht : 0 < t) :
    ∃ m : ℕ, 0 < m ∧ ((d * (Nat.log p (m * D) + 1) : ℕ) : ℝ) < (m : ℝ) * t := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max (D : ℝ) (4 * d / t))
  have hD : D < k := by exact_mod_cast ((le_max_left _ _).trans_lt hk)
  have hk' : 4 * (d : ℝ) < k * t :=
    (div_lt_iff₀ ht).mp ((le_max_right _ _).trans_lt hk)
  have hkpos : 0 < (k : ℝ) := by exact_mod_cast (Nat.zero_le D).trans_lt hD
  let m := p ^ (2 * k)
  refine ⟨m,pow_pos hp.pos _,?_⟩
  have hl : Nat.log p (m * D) ≤ 3*k := by
    have hb : D ≤ p^k := (hD.trans (Nat.lt_pow_self hp.one_lt)).le
    calc
      _ ≤ Nat.log p (m * p^k) := Nat.log_mono_right (Nat.mul_le_mul_left _ hb)
      _ = _ := by rw [show m = p^(2*k) by rfl,← pow_add,Nat.log_pow hp.one_lt]; omega
  have hs : k ^ 2 ≤ m := by
    have h := (Nat.two_mul_sq_add_one_le_two_pow_two_mul k).trans
      (Nat.pow_le_pow_left hp.two_le (2*k))
    exact Nat.le_trans (by omega : k ^ 2 ≤ 2 * k ^ 2 + 1) h
  calc
    _ ≤ ((d * (4 * k) : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.mul_le_mul_left _ (by omega))
    _ = 4 * d * (k : ℝ) := by push_cast; ring
    _ < (k * t) * k := mul_lt_mul_of_pos_right hk' hkpos
    _ = (k : ℝ)^2 * t := by ring
    _ ≤ (m : ℝ) * t := mul_le_mul_of_nonneg_right (by exact_mod_cast hs) ht.le

theorem integral_of_polar_systems (hp : p.Prime)
    (hv : NormalizedAt p v) (ha : Nonarch v)
    (d D : ℕ) (x : K) (h : ∀ m : ℕ, 0 < m → PolarSystem v d (m * D) (x ^ m)) :
    AtLeast v 0 x := by
  by_cases hz : x = 0
  · exact Or.inl hz
  right
  by_contra! hx
  obtain ⟨m,hm,hl⟩ := beats_log hp d D (neg_pos.mpr hx)
  have hs := ((h m hm).lower hv ha).resolve_left (pow_ne_zero _ hz)
  rw [hv.pow hz] at hs
  rw [mul_neg] at hl
  linarith


open LeanK6.GroundField
variable {L : Type*} [Field L] (f : AlgebraicClosure ℚ →+* L)
    (p : ℕ) [Fact p.Prime] (N : ℕ)

/-- A concrete finite contraction in component coordinates, including the
meridian and padded braid descriptions required in §5.1. -/
inductive RibbonProduct : PadicAlgCl p → Prop where
  | ofComponents {C : Type} [Fintype C] [DecidableEq C] {X Y : C → Type}
      [∀ c, Fintype (X c)] [∀ c, Nonempty (X c)]
      [∀ c, Fintype (Y c)] [∀ c, DecidableEq (Y c)]
      {D : ∀ c, Y c → Type} [∀ c e, Fintype (D c e)]
      (G : ∀ c, Wiring (X c) (Y c)) (h : ∀ c, (G c).Connected)
      (hout : ∀ c x, (G c).outputs x ≤ 2)
      (A : ∀ c, Entries (X c) (D c) (PadicAlgCl p))
      (hx : ∀ c, Ribbons (LinkValue f p) N (G c) (A c)) :
      RibbonProduct (contract (juxtapose A))

theorem RibbonProduct.integral (hN : N ≠ 0) {x : PadicAlgCl p}
    (h : RibbonProduct f p N x) : AtLeast (finiteValue p) 0 x := by
  cases h with
  | ofComponents G h hout A hx => exact complete_from_ribbons f p hN G h hout A hx

/-- The triangular identities for the permutation operators of the
tensor tuple, for every positive power. -/
def PolarRibbons (d D : ℕ) (x : PadicAlgCl p) : Prop :=
  ∀ m : ℕ, 0 < m →
    ∃ (n : ℕ) (T : Fin n → Fin n → ℤ) (a y Z : Fin n → PadicAlgCl p),
      (∀ i, PolarEntry (finiteValue p) d (m * D) (y i)) ∧
      (∀ i, a i = y i + ∑ j ∈ Finset.Iio i, (T i j : PadicAlgCl p) * a j) ∧
      (∀ i, RibbonProduct f p N (Z i)) ∧ x ^ m = ∑ i, Z i * a i

theorem integral_of_polar_ribbons (hN : N ≠ 0)
    {d D : ℕ} {x : PadicAlgCl p} (h : PolarRibbons f p N d D x) :
    AtLeast (finiteValue p) 0 x := by
  apply integral_of_polar_systems (Fact.out : p.Prime)
    (finiteValue_normalized p) (finiteValue_nonarch p) d D
  intro m hm
  obtain ⟨n,T,a,y,Z,hy,ht,hZ,he⟩ := h m hm
  exact ⟨n,T,a,y,Z,hy,ht,fun i => RibbonProduct.integral f p N hN (hZ i),he⟩

/-- An inverse power of a uniformizer cannot occur as such an invariant value. In the
absence of a special fiber, geometric power-reductivity supplies the lift. -/
theorem no_inverse_uniformizer (hN : N ≠ 0)
    {π : PadicAlgCl p} (hπ : π ≠ 0) (hpos : 0 < finiteValue p π)
    {t : ℕ} (ht : 0 < t) (d D : ℕ) :
    ¬ PolarRibbons f p N d D ((π ^ t)⁻¹) := by
  intro h
  have hv := finiteValue_normalized p
  have hi := (integral_of_polar_ribbons f p N hN h).resolve_left (inv_ne_zero (pow_ne_zero t hπ))
  have hh := hv.mul _ _ (pow_ne_zero t hπ) (inv_ne_zero (pow_ne_zero t hπ))
  rw [mul_inv_cancel₀ (pow_ne_zero _ hπ),hv.pow hπ] at hh
  have hp' : 0 < (t : ℝ) * finiteValue p π := mul_pos (Nat.cast_pos.mpr ht) hpos
  have h1 : finiteValue p 1 = 0 := by simpa using hv.nat 1 one_ne_zero
  linarith

end LeanK6.IntegralTensors
