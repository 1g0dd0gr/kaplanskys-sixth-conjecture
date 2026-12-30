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

public import LeanK6.TensorNorms.ValuedFields.UltraComplete
public import LeanK6.TensorNorms.ValuedFields.UltraAlgebraic
public import LeanK6.Divisibility.PartialTraces.DenseValues

@[expose] public section

/-!
# The valued extension in §5

For every prime p the field `Local p` is algebraically closed of characteristic
zero and contains ℚ̅_p isometrically. Its valuation is normalized by ν(p) = 1
and attains every real value. Spherical completeness is expressed by
`local_spherical`, including singleton balls. The ultralimit estimate
`le_ν_reduce` applies over the same field.
-/

noncomputable section
namespace LeanK6.Ultra

open Filter Topology
open LeanK6.GroundField LeanK6.TracePairing LeanK6.PartialTrace
open scoped NNReal

variable (p : ℕ) [hp : Fact p.Prime]

/-- A concrete algebraically closed extension of ℚ̅_p. -/
abbrev Local := Extension (PadicAlgCl p)

/-- Multiplicative magnitude on the extension. -/
abbrev mag : Valuation (Local p) ℝ≥0 := value (PadicAlgCl p)

/-- The additive normalization away from zero. -/
def finiteLocal (x : Local p) : ℝ := -Real.log (mag p x : ℝ) / Real.log p

private theorem logp_pos : 0 < Real.log (p : ℝ) :=
  Real.log_pos (by exact_mod_cast hp.out.one_lt)

/-- Constant sequences have exactly their original value. -/
theorem finiteLocal_base (x : PadicAlgCl p) :
    finiteLocal p (base _ x) = finiteValue p x := by
  rw [finiteLocal, mag, value_base]
  rfl

private theorem mag_pos {x : Local p} (hx : x ≠ 0) : 0 < (mag p x : ℝ) :=
  NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ((mag p).ne_zero_iff.mpr hx))

theorem finiteLocal_normalized : NormalizedAt p (finiteLocal p) where
  mul x y hx hy := by
    unfold finiteLocal
    rw [Valuation.map_mul, NNReal.coe_mul, Real.log_mul (mag_pos p hx).ne' (mag_pos p hy).ne',
      neg_add, add_div]
  nat n hn := by
    rw [← map_natCast (base (PadicAlgCl p)), finiteLocal_base]
    exact (finiteValue_normalized p).nat _ hn

private theorem finiteLocal_anti {x y : Local p} (hx : x ≠ 0)
    (hxy : mag p x ≤ mag p y) : finiteLocal p y ≤ finiteLocal p x :=
  div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log (mag_pos p hx)
    (NNReal.coe_le_coe.mpr hxy))) (logp_pos p).le

theorem finiteLocal_nonarch : Nonarch (finiteLocal p) := by
  intro c x y hx hy
  rcases hx with rfl | hx
  · simpa only [zero_add] using hy
  rcases hy with rfl | hy
  · rw [add_zero]; exact Or.inr hx
  by_cases h : x + y = 0
  · exact Or.inl h
  right
  rcases le_max_iff.mp ((mag p).map_add x y) with h' | h'
  · exact hx.trans (finiteLocal_anti p h h')
  · exact hy.trans (finiteLocal_anti p h h')

/-- Full additive valuation with +∞ at zero. -/
def ν : AddValuation (Local p) (WithTop ℝ) :=
  addValue (finiteLocal_normalized p) (finiteLocal_nonarch p)

theorem ν_base (x : PadicAlgCl p) : ν p (base _ x) = localValue p x := by
  by_cases hx : x = 0
  · rw [hx, map_zero, AddValuation.map_zero, AddValuation.map_zero]
  have hn : base (PadicAlgCl p) x ≠ 0 :=
    (map_ne_zero_iff _ (base (PadicAlgCl p)).injective).mpr hx
  rw [ν, localValue, addValue_of_ne_zero _ _ hn, addValue_of_ne_zero _ _ hx, finiteLocal_base]

theorem ν_prime : ν p (p : Local p) = 1 := by
  rw [← map_natCast (base (PadicAlgCl p)), ν_base, localValue_prime]

/-- Radius corresponding to the additive lower bound t. -/
def radius (p : ℕ) (t : ℝ) : ℝ≥0 :=
  ⟨Real.exp (-(t * Real.log p)), (Real.exp_pos _).le⟩

private theorem radius_pos (p : ℕ) (t : ℝ) : 0 < radius p t :=
  NNReal.coe_pos.mp (Real.exp_pos _)

theorem le_ν_iff (x : Local p) (t : ℝ) :
    (t : WithTop ℝ) ≤ ν p x ↔ mag p x ≤ radius p t := by
  by_cases hx : x = 0
  · simp [hx]
  rw [ν, addValue_of_ne_zero _ _ hx, WithTop.coe_le_coe, finiteLocal, le_div_iff₀ (logp_pos p),
    le_neg, ← Real.exp_le_exp, Real.exp_log (mag_pos p hx)]
  exact NNReal.coe_le_coe (r₁ := mag p x) (r₂ := radius p t)

theorem ν_eq_of_mag {x : Local p} {t : ℝ} (h : mag p x = radius p t) :
    ν p x = (t : WithTop ℝ) := by
  have hx : x ≠ 0 := (mag p).ne_zero_iff.mp (h.trans_ne (radius_pos _ _).ne')
  rw [ν, addValue_of_ne_zero _ _ hx, finiteLocal, h]
  change ((-Real.log (Real.exp (-(t * Real.log p))) / Real.log p : ℝ) : WithTop ℝ) = _
  rw [Real.log_exp, neg_neg, mul_div_cancel_right₀ _ (logp_pos p).ne']

private theorem norm_radius {x : PadicAlgCl p} (hx : x ≠ 0) :
    ‖x‖ = Real.exp (-(finiteValue p x * Real.log p)) := by
  rw [finiteValue, div_mul_cancel₀ _ (logp_pos p).ne', neg_neg, Real.exp_log (norm_pos_iff.mpr hx)]

/-- Every real t occurs as a valuation. Take the class of a sequence whose valuations
converge to t. -/
theorem all_real_values (t : ℝ) :
    ∃ x : Local p, x ≠ 0 ∧ ν p x = (t : WithTop ℝ) := by
  obtain ⟨δ, _, hδ, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose a ha hb hc using fun n => local_dense p t (δ n) (hδ n)
  have hl : Tendsto (fun n => finiteValue p (a n)) atTop (𝓝 t) := by
    have ht' := (tendsto_const_nhds (x := t)).sub ht
    rw [sub_zero] at ht'
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht' tendsto_const_nhds
      (fun n => sub_le_iff_le_add.mpr (hc n)) hb
  have hlim : Tendsto (fun n => ‖a n‖₊) U (𝓝 (radius p t)) := by
    apply NNReal.tendsto_coe.mp
    have he := (hl.mul_const (Real.log p)).neg.rexp.mono_left Nat.hyperfilter_le_atTop
    refine he.congr' (Eventually.of_forall (fun n => ?_))
    exact (norm_radius p (ha n)).symm
  obtain ⟨x, hx⟩ := exists_with_limit hlim
  exact ⟨x, (mag p).ne_zero_iff.mp (hx.trans_ne (radius_pos _ _).ne'), ν_eq_of_mag p hx⟩

/-- Spherical completeness, in additive normalizations. -/
theorem local_nested {I : Type*} (x : I → Local p) (t : I → ℝ)
    (h : ∀ i j,
      {y | (t i : WithTop ℝ) ≤ ν p (y - x i)} ⊆ {y | (t j : WithTop ℝ) ≤ ν p (y - x j)} ∨
      {y | (t j : WithTop ℝ) ≤ ν p (y - x j)} ⊆ {y | (t i : WithTop ℝ) ≤ ν p (y - x i)}) :
    ∃ y : Local p, ∀ i, (t i : WithTop ℝ) ≤ ν p (y - x i) := by
  simp only [le_ν_iff] at h ⊢
  exact nested_closed_balls x (fun i => radius p (t i)) h

/-- Include singleton balls (threshold +∞). -/
def radiusTop (p : ℕ) (t : WithTop ℝ) : ℝ≥0 := WithTop.recTopCoe 0 (radius p) t

theorem le_ν_iff_top (x : Local p) (t : WithTop ℝ) :
    t ≤ ν p x ↔ mag p x ≤ radiusTop p t := by
  induction t using WithTop.recTopCoe with
  | top =>
    change ⊤ ≤ ν p x ↔ mag p x ≤ 0
    rw [top_le_iff, nonpos_iff_eq_zero]
    exact not_iff_not.mp ((ν p).ne_top_iff.trans (mag p).ne_zero_iff.symm)
  | coe t => exact le_ν_iff p x t

/-- The center inequality is the form convenient for best approximation.
No choice of ordering or countability hypothesis on I is needed. -/
theorem local_spherical {I : Type*} (x : I → Local p) (t : I → WithTop ℝ)
    (h : ∀ i j, min (t i) (t j) ≤ ν p (x i - x j)) :
    ∃ y : Local p, ∀ i, t i ≤ ν p (y - x i) := by
  simp only [le_ν_iff_top]
  apply spherical
  intro i j
  rw [le_max_iff, ← le_ν_iff_top, ← le_ν_iff_top, ← min_le_iff]
  exact h i j

/-- The entire value group, with +∞ represented by zero. -/
theorem ν_surjective : Function.Surjective (ν p) := by
  intro t
  induction t using WithTop.recTopCoe with
  | top => exact ⟨0, (ν p).map_zero⟩
  | coe t =>
    obtain ⟨x, _, hx⟩ := all_real_values p t
    exact ⟨x, hx⟩

/-- Embedding of the algebraic coefficient field into the valued extension. -/
def scalarEmbedding : AlgebraicClosure ℚ →+* Local p :=
  (base _).comp (localEmbedding p)

theorem scalar_value (a : AlgebraicClosure ℚ) :
    ν p (scalarEmbedding p a) = localValue p (localEmbedding p a) :=
  ν_base p _

/-- The same specialized table is available over the final valued field. -/
theorem valid_scalar {ι : Type*} [Fintype ι] [DecidableEq ι] {t : Table ι}
    {x : Slot ι → AlgebraicClosure ℚ} (hx : Valid t x) :
    Valid t (scalarEmbedding p ∘ x) := hx.map (scalarEmbedding p)

/-- A uniform lower bound on any set in the ultrafilter survives
reduction. In particular this applies to eventually integral coordinates. -/
theorem le_ν_reduce (x : bounded (PadicAlgCl p)) (t : WithTop ℝ)
    (h : ∀ᶠ j in U, t ≤ localValue p (x.val j)) :
    t ≤ ν p (reduce (PadicAlgCl p) x) := by
  apply (le_ν_iff_top p _ t).mpr
  apply value_reduce_le
  filter_upwards [h] with j hj
  have hh := (le_ν_iff_top p (base _ (x.val j)) t).mp (by rwa [ν_base])
  rwa [mag, value_base] at hh

/-- The finite-part normalization used for the stages is exactly the
one above on the nonzero locus. -/
theorem finite_local_eq {x : Local p} (hx : x ≠ 0) :
    finitePart (ν p) x = finiteLocal p x := by
  rw [finitePart, ν, addValue_of_ne_zero _ _ hx, WithTop.untopD_coe]

theorem all_finiteLocal_values (t : ℝ) :
    ∃ x : Local p, x ≠ 0 ∧ finiteLocal p x = t := by
  obtain ⟨x, hx, he⟩ := all_real_values p t
  rw [ν, addValue_of_ne_zero _ _ hx, WithTop.coe_eq_coe] at he
  exact ⟨x, hx, he⟩

end LeanK6.Ultra
