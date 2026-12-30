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

public import LeanK6.Algebra.GroundField
public import LeanK6.Divisibility.PrimeValuations.BoundedPowers
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.RingTheory.Valuation.Integral
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.FieldTheory.IsAlgClosed.Spectrum

@[expose] public section

/-!
# Arithmetic transport in Sections 4 and 5

The same Hopf table and a finite list of local entries descend to a single
finite extension of ℚ_p. The p-adic norm supplies an additive valuation with
ν(0) = +∞ and ν(p) = 1.

For matrices over the algebraic closure of ℚ, integrality of the eigenvalues
of positive powers after one embedding implies local integrality of the
dimension-weighted trace, including a root of unity for the framing.
The spectral hypotheses and the identification of the link with the
weighted trace are separate steps in the manuscript.
-/

noncomputable section
namespace LeanK6.GroundField
open LeanK6.TracePairing
open scoped NNReal

section Transport

variable {ι L : Type*} [Fintype ι] [DecidableEq ι] [Field L]
variable {t : Table ι}

/-- A finite list of coordinates in an algebraic extension is defined
over a single finite extension, which can be chosen as the subfield it generates. -/
theorem finite_coordinates (K : Type*) [Field K] [Algebra K L] [Algebra.IsAlgebraic K L]
    {J : Type*} [Finite J] (z : J → L) :
    ∃ E : IntermediateField K L, FiniteDimensional K E ∧
      ∃ w : J → E, E.val ∘ w = z := by
  let E := IntermediateField.adjoin K (Set.range z)
  have hE : FiniteDimensional K E :=
    IntermediateField.finiteDimensional_adjoin (fun y _ =>
      (Algebra.IsAlgebraic.isAlgebraic (R := K) y).isIntegral)
  refine ⟨E, hE, fun j => ⟨z j, ?_⟩, rfl⟩
  exact IntermediateField.subset_adjoin K _ (Set.mem_range_self j)

/-- Simultaneous definition of the Hopf table and any auxiliary finite
tuple over the same finite subextension. -/
theorem finite_table_and_coordinates (K : Type*) [Field K] [Algebra K L]
    [Algebra.IsAlgebraic K L] {y : Slot ι → L} (hy : Valid t y)
    {J : Type*} [Finite J] (z : J → L) :
    ∃ E : IntermediateField K L, FiniteDimensional K E ∧
      ∃ (u : Slot ι → E) (w : J → E), Valid t u ∧ E.val ∘ u = y ∧ E.val ∘ w = z := by
  obtain ⟨E, he, v, hv⟩ := finite_coordinates K (Sum.elim y z)
  have hu : E.val ∘ (v ∘ Sum.inl) = y := funext fun i => congrFun hv (Sum.inl i)
  refine ⟨E, he, v ∘ Sum.inl, v ∘ Sum.inr, ?_, hu, ?_⟩
  · apply (valid_map_iff E.val.toRingHom).mp
    change Valid t (E.val ∘ (v ∘ Sum.inl))
    rwa [hu]
  · exact funext fun j => congrFun hv (Sum.inr j)

end Transport

section Local

variable (p : ℕ) [hp : Fact p.Prime]

/-- Finite part of the normalized additive p-adic valuation. The real value at
zero is arbitrary. The inequalities use `AtLeast`, which assigns +∞ to zero. -/
def finiteValue (x : PadicAlgCl p) : ℝ :=
  -Real.log ‖x‖ / Real.log p

private theorem logPrime_pos : 0 < Real.log (p : ℝ) :=
  Real.log_pos (by exact_mod_cast hp.out.one_lt)

/-- The p-adic norm extending the one on ℚ_p satisfies the arithmetic conditions. -/
theorem finiteValue_normalized : NormalizedAt p (finiteValue p) where
  mul x y hx hy := by
    unfold finiteValue
    rw [norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hx) (norm_ne_zero_iff.mpr hy),
      neg_add, add_div]
  nat n hn := by
    unfold finiteValue
    rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), PadicAlgCl.norm_extends,
      Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr hn), Padic.valuation_natCast,
      Real.log_zpow, Int.cast_neg, Int.cast_natCast, neg_mul, neg_neg,
      mul_div_cancel_right₀ _ (logPrime_pos p).ne', Nat.factorization_def n hp.out]

theorem finiteValue_prime : finiteValue p (p : PadicAlgCl p) = 1 := by
  rw [(finiteValue_normalized p).nat _ hp.out.ne_zero, hp.out.factorization_self, Nat.cast_one]

private theorem finiteValue_anti {x y : PadicAlgCl p} (hx : x ≠ 0) (hxy : ‖x‖ ≤ ‖y‖) :
    finiteValue p y ≤ finiteValue p x :=
  div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log (norm_pos_iff.mpr hx) hxy))
    (logPrime_pos p).le

theorem finiteValue_nonarch : Nonarch (finiteValue p) := by
  intro c x y hx hy
  rcases hx with rfl | hx
  · simpa only [zero_add] using hy
  rcases hy with rfl | hy
  · rw [add_zero]
    exact Or.inr hx
  by_cases h : x + y = 0
  · exact Or.inl h
  right
  rcases le_max_iff.mp (PadicAlgCl.isNonarchimedean p x y) with h' | h'
  · exact hx.trans (finiteValue_anti p h h')
  · exact hy.trans (finiteValue_anti p h h')

/-- Fix one comparison embedding for every entry. -/
def localEmbedding : AlgebraicClosure ℚ →+* PadicAlgCl p :=
  algebraicEmbedding (PadicAlgCl p)

theorem finiteValue_of_integral {x : PadicAlgCl p} (hx : IsIntegral ℤ x) :
    AtLeast (finiteValue p) 0 x := by
  let v := (PadicAlgCl.valued p).v
  have hx' : IsIntegral v.integer x := hx.tower_top
  have h : v x ≤ 1 := (Valuation.integer.integers v).isIntegral_iff_v_le_one.mp hx'
  have hb : ‖x‖ ≤ 1 := by
    change ((v x : ℝ≥0) : ℝ) ≤ 1
    exact_mod_cast h
  exact Or.inr (div_nonneg (neg_nonneg.mpr (Real.log_nonpos (norm_nonneg x) hb))
    (logPrime_pos p).le)

end Local

section Valuation

variable {K : Type*} [Field K] {v : K → ℝ} {p : ℕ}

open Classical in
def extendValue (v : K → ℝ) (x : K) : WithTop ℝ :=
  if x = 0 then ⊤ else (v x : WithTop ℝ)

theorem extendValue_iff (v : K → ℝ) (x : K) (c : ℝ) :
    (c : WithTop ℝ) ≤ extendValue v x ↔ AtLeast v c x := by
  by_cases hx : x = 0 <;> simp [extendValue, AtLeast, hx]

/-- The lower bounds for the finite part determine the additive valuation with value +∞ at
zero. -/
def addValue (hv : NormalizedAt p v) (ha : Nonarch v) : AddValuation K (WithTop ℝ) := by
  refine AddValuation.of (extendValue v) ?_ ?_ ?_ ?_
  · simp [extendValue]
  · have h1 := hv.nat 1 one_ne_zero
    simp only [Nat.cast_one, Nat.factorization_one, zero_apply, Nat.cast_zero] at h1
    simp [extendValue, h1]
  · intro x y
    by_cases hx : x = 0
    · rw [hx, zero_add]; exact min_le_right _ _
    by_cases hy : y = 0
    · rw [hy, add_zero]; exact min_le_left _ _
    have h := ha (min (v x) (v y)) x y (Or.inr (min_le_left _ _)) (Or.inr (min_le_right _ _))
    rw [show extendValue v x = (v x : WithTop ℝ) by simp [extendValue, hx],
        show extendValue v y = (v y : WithTop ℝ) by simp [extendValue, hy],
        ← WithTop.coe_min, extendValue_iff]
    exact h
  · intro x y
    by_cases hx : x = 0
    · subst x; simp [extendValue]
    by_cases hy : y = 0
    · subst y; simp [extendValue]
    simp [extendValue, hx, hy, hv.mul x y hx hy, WithTop.coe_add]

theorem le_addValue_iff (hv : NormalizedAt p v) (ha : Nonarch v) (x : K) (c : ℝ) :
    (c : WithTop ℝ) ≤ addValue hv ha x ↔ AtLeast v c x :=
  extendValue_iff v x c

theorem addValue_of_ne_zero (hv : NormalizedAt p v) (ha : Nonarch v) {x : K} (hx : x ≠ 0) :
    addValue hv ha x = (v x : WithTop ℝ) := by
  change extendValue v x = _
  simp [extendValue, hx]

variable (p) [hp : Fact p.Prime]

/-- The normalized additive valuation on ℚ̅_p, including its value at zero. -/
def localValue : AddValuation (PadicAlgCl p) (WithTop ℝ) :=
  addValue (finiteValue_normalized p) (finiteValue_nonarch p)

theorem localValue_prime : localValue p (p : PadicAlgCl p) = 1 := by
  rw [localValue, addValue_of_ne_zero _ _ (Nat.cast_ne_zero.mpr hp.out.ne_zero),
    finiteValue_prime, WithTop.coe_one]

/-- At the level of the finite tuple in §5 the field extension can be
chosen to contain all the entries of the same embedded Hopf table. -/
theorem local_table_and_coordinates {ι J : Type*} [Fintype ι] [DecidableEq ι] [Finite J]
    {t : Table ι} {x : Slot ι → AlgebraicClosure ℚ} (hx : Valid t x)
    (z : J → PadicAlgCl p) :
    ∃ E : IntermediateField ℚ_[p] (PadicAlgCl p), FiniteDimensional ℚ_[p] E ∧
      ∃ (u : Slot ι → E) (w : J → E), Valid t u ∧
        E.val ∘ u = localEmbedding p ∘ x ∧ E.val ∘ w = z :=
  finite_table_and_coordinates ℚ_[p] (hx.map (localEmbedding p)) z

end Valuation

section Spectrum

variable {K L : Type*} [Field K] [Field L]
variable {n : Type*} [Fintype n] [DecidableEq n]
variable (f : K →+* L) (A : Matrix n n K)

/-- Field embeddings and positive powers act on eigenvalues without a diagonalizability or
simple-spectrum hypothesis. -/
theorem root_map_pow {z : K} (hz : A.charpoly.IsRoot z) (m : ℕ) :
    ((A.map f) ^ m).charpoly.IsRoot (f z ^ m) := by
  have h : f z ∈ spectrum L (A.map f) := by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map]
    exact hz.map f
  rw [← Matrix.mem_spectrum_iff_isRoot_charpoly]
  exact spectrum.pow_mem_pow _ _ h

/-- Integrality of the spectrum of a positive power after scalar extension
already implies integrality of the original trace over the source field. -/
theorem integral_trace_of_power_spectrum [IsAlgClosed K] {m : ℕ} (hm : 0 < m)
    (hs : ∀ y : L, ((A.map f) ^ m).charpoly.IsRoot y → IsIntegral ℤ y) :
    IsIntegral ℤ (Matrix.trace A) := by
  rw [Matrix.trace_eq_sum_roots_charpoly]
  apply IsIntegral.multiset_sum
  intro z hz
  have hr := (Polynomial.mem_roots A.charpoly_monic.ne_zero).mp hz
  apply (isIntegral_algHom_iff f.toIntAlgHom f.injective).mp
  exact IsIntegral.of_pow hm (hs _ (root_map_pow f A hr m))

variable {I : Type*} [Fintype I] {J : I → Type*}
variable [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]

/-- Integrality of the weighted trace for natural number weights, a finite-order
framing scalar and matrices whose positive powers have integral eigenvalues. -/
theorem integral_weighted_trace [IsAlgClosed K]
    (B : ∀ i, Matrix (J i) (J i) K) (d : I → ℕ)
    (hs : ∀ i, ∃ m : ℕ, 0 < m ∧ ∀ y : L,
      (((B i).map f) ^ m).charpoly.IsRoot y → IsIntegral ℤ y)
    {θ : K} {r : ℕ} (hr : 0 < r) (hθ : θ ^ r = 1) :
    IsIntegral ℤ (θ * ∑ i, (d i : K) * Matrix.trace (B i)) := by
  have hi : IsIntegral ℤ θ := IsIntegral.of_pow hr (by rw [hθ]; exact isIntegral_one)
  apply hi.mul
  apply IsIntegral.sum
  intro i _
  obtain ⟨m, hm, hb⟩ := hs i
  simpa only [nsmul_eq_mul] using (integral_trace_of_power_spectrum f (B i) hm hb).nsmul (d i)

/-- Transfer the weighted trace from a characteristic-zero algebraic
coefficient field to any prescribed local embedding. The source tests
may be made in a different field, for instance ℂ. -/
theorem weighted_trace_nonnegative [IsAlgClosed K]
    (p : ℕ) [Fact p.Prime] (g : K →+* PadicAlgCl p)
    (B : ∀ i, Matrix (J i) (J i) K) (d : I → ℕ)
    (hs : ∀ i, ∃ m : ℕ, 0 < m ∧ ∀ y : L,
      (((B i).map f) ^ m).charpoly.IsRoot y → IsIntegral ℤ y)
    {θ : K} {r : ℕ} (hr : 0 < r) (hθ : θ ^ r = 1) :
    AtLeast (finiteValue p) 0 (g θ * ∑ i, (d i : PadicAlgCl p) * Matrix.trace ((B i).map g)) := by
  have hi := integral_weighted_trace f B d hs hr hθ
  have h : IsIntegral ℤ (g (θ * ∑ i, (d i : K) * Matrix.trace (B i))) :=
    hi.map g.toIntAlgHom
  simp only [map_mul, map_sum, map_natCast, AddMonoidHom.map_trace] at h
  exact finiteValue_of_integral p h

end Spectrum

section LocalCorollaries

variable (p : ℕ) [Fact p.Prime]

/-- An algebraic unit has valuation precisely zero after any chosen
embedding into the p-adic algebraic closure. -/
theorem localValue_map_unit {K : Type*} [Field K] (g : K →+* PadicAlgCl p)
    {x : K} (hx : x ≠ 0) (hi : IsIntegral ℤ x) (hj : IsIntegral ℤ x⁻¹) :
    localValue p (g x) = 0 := by
  have hn : g x ≠ 0 := (map_ne_zero_iff g g.injective).mpr hx
  have hni : g (x⁻¹) ≠ 0 := by rw [map_inv₀]; exact inv_ne_zero hn
  have hge := (finiteValue_of_integral p (x := g x) (hi.map g.toIntAlgHom)).resolve_left hn
  have hge' := (finiteValue_of_integral p (x := g x⁻¹) (hj.map g.toIntAlgHom)).resolve_left hni
  have he := (finiteValue_normalized p).mul _ _ hn hni
  have h1 := (finiteValue_normalized p).nat 1 one_ne_zero
  simp only [Nat.cast_one, Nat.factorization_one, zero_apply, Nat.cast_zero] at h1
  rw [← map_mul, mul_inv_cancel₀ hx, map_one, h1] at he
  have hz : finiteValue p (g x) = 0 :=
    le_antisymm ((le_add_of_nonneg_right hge').trans_eq he.symm) hge
  rw [localValue, addValue_of_ne_zero _ _ hn, hz, WithTop.coe_zero]

/-- Direct specialization of the arithmetic trace conclusion at the
fixed embedding of ℚ̅. The empty index type is allowed. -/
theorem local_weighted_trace {L : Type*} [Field L] (f : AlgebraicClosure ℚ →+* L)
    {I : Type*} [Fintype I] {J : I → Type*} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    (B : ∀ i, Matrix (J i) (J i) (AlgebraicClosure ℚ)) (d : I → ℕ)
    (hs : ∀ i, ∃ m : ℕ, 0 < m ∧ ∀ y : L,
      (((B i).map f) ^ m).charpoly.IsRoot y → IsIntegral ℤ y)
    {θ : AlgebraicClosure ℚ} {r : ℕ} (hr : 0 < r) (hθ : θ ^ r = 1) :
    0 ≤ localValue p (localEmbedding p θ * ∑ i,
      (d i : PadicAlgCl p) * Matrix.trace ((B i).map (localEmbedding p))) :=
  (le_addValue_iff _ _ _ 0).mpr
    (weighted_trace_nonnegative f p (localEmbedding p) B d hs hr hθ)

end LocalCorollaries

end LeanK6.GroundField
