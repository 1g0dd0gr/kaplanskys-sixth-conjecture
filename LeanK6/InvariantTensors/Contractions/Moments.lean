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

public import LeanK6.Divisibility.PrimeValuations.BoundedPowers
public import Mathlib.Algebra.DirectSum.LinearMap
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

/-!
# Uniform bounds for power traces (Section 5.2)

Invert the fixed Vandermonde matrix on consecutive power traces to obtain
uniform lower valuation bounds for the individual weighted powers.
-/

noncomputable section
namespace LeanK6.TracePairing

variable {K : Type*} [Field K] {p : ℕ} {v : K → ℝ}

section Scalar

private theorem scale_bound (hv : NormalizedAt p v) {c : ℝ} {x : K}
    (hx : AtLeast v c x) (y : K) :
    AtLeast v (c + v y) (x * y) := by
  by_cases hy : y = 0
  · exact Or.inl (by rw [hy, mul_zero])
  by_cases hz : x = 0
  · exact Or.inl (by rw [hz, zero_mul])
  right
  rw [hv.mul _ _ hz hy]
  exact add_le_add_left (hx.resolve_left hz) _

private theorem lower_bound {c d : ℝ} {x : K} (hx : AtLeast v d x) (h : c ≤ d) :
    AtLeast v c x :=
  Or.imp_right (h.trans ·) hx

private theorem nonnegative_single (hv : NormalizedAt p v) {z a : K} (ha : a ≠ 0)
    {c : ℝ} (hb : ∀ m : ℕ, 0 < m → AtLeast v c (a * z ^ m)) : AtLeast v 0 z := by
  by_cases hz : z = 0
  · exact Or.inl hz
  right
  by_contra! h
  have hpos := neg_pos.mpr h
  obtain ⟨m, hm⟩ := exists_nat_gt (max ((v a - c) / (-v z)) 0)
  obtain ⟨hlt, h0⟩ := max_lt_iff.mp hm
  have hh := (hb m (Nat.cast_pos.mp h0)).resolve_left (mul_ne_zero ha (pow_ne_zero _ hz))
  rw [hv.mul _ _ ha (pow_ne_zero _ hz), hv.pow hz m] at hh
  have hu := (div_lt_iff₀ hpos).mp hlt
  rw [mul_neg, lt_neg, neg_sub, lt_sub_iff_add_lt'] at hu
  exact not_lt_of_ge hh hu

variable {ι : Type*}

open Matrix in
/-- A fixed inverse Vandermonde matrix on the distinct bases recovers
the weighted powers from a window of consecutive moments. Thus a single
lower bound on the moments gives a lower bound independent of m for
each weighted power, even if the inverse has denominators. -/
theorem weighted_power_bound {d : ℕ} (hv : NormalizedAt p v) (ha : Nonarch v)
    (z a : Fin d → K) (hz : Function.Injective z)
    {c : ℝ} (hb : ∀ m : ℕ, 0 < m → AtLeast v c (∑ i, a i * z i ^ m)) (j : Fin d) :
    ∃ C : ℝ, ∀ m : ℕ, 0 < m → AtLeast v C (a j * z j ^ m) := by
  let M := vandermonde z
  have hinv : IsUnit M.det := isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr hz)
  obtain ⟨C,hC⟩ := (Set.finite_range (fun k => c + v (M⁻¹ k j))).bddBelow
  refine ⟨C, fun m hm => ?_⟩
  let w : Fin d → K := fun i => a i * z i ^ m
  have window (k : Fin d) : (w ᵥ* M) k = ∑ i, a i * z i ^ (m + k.val) := by
    simp only [vecMul_apply_eq_sum, M, w, vandermonde_apply, pow_add, mul_assoc]
  have recover : (w ᵥ* M) ᵥ* M⁻¹ = w := by
    rw [vecMul_vecMul, mul_nonsing_inv M hinv, vecMul_one]
  change AtLeast v C (w j)
  rw [← congrFun recover j, vecMul_apply_eq_sum]
  refine Finset.sum_induction _ (AtLeast v C) (ha C) (Or.inl rfl) ?_
  intro k _
  rw [window]
  exact lower_bound (scale_bound hv (hb _ (Nat.add_pos_left hm k.val)) (M⁻¹ k j))
    (hC ⟨k,rfl⟩)

/-- Apply the preceding inversion to a finite set of distinct modes. -/
theorem nonnegative_of_moment_bound (hv : NormalizedAt p v) (ha : Nonarch v)
    (s : Finset ι) (z a : ι → K) (hinj : Set.InjOn z ↑s)
    {c : ℝ} (hb : ∀ m : ℕ, 0 < m → AtLeast v c (∑ i ∈ s, a i * z i ^ m))
    {j : ι} (hj : j ∈ s) (hne : a j ≠ 0) : AtLeast v 0 (z j) := by
  classical
  let e := (Fintype.equivFin (↥s)).symm
  have h : Function.Injective (fun i => z (e i)) := by
    intro i k h
    exact e.injective (Subtype.ext (hinj (e i).property (e k).property h))
  have moment (m : ℕ) (hm : 0 < m) :
      AtLeast v c (∑ i, a (e i) * z (e i) ^ m) := by
    rw [e.sum_comp (fun x : ↥s => a x * z x ^ m)]
    simpa only [← Finset.sum_attach s (fun i => a i * z i ^ m)] using! hb m hm
  obtain ⟨C,hC⟩ := weighted_power_bound hv ha _ (fun i => a (e i)) h moment (e.symm ⟨j,hj⟩)
  exact nonnegative_single hv hne (c := C) (by simpa only [e.apply_symm_apply] using hC)

end Scalar

section NatWeights

variable {ι : Type*} [CharZero K]

/-- For positive natural multiplicities no term drops out in characteristic
zero, including when some multiplicities are divisible by p. -/
theorem nat_weighted_nonnegative (hv : NormalizedAt p v) (ha : Nonarch v)
    (s : Finset ι) (z : ι → K) (n : ι → ℕ)
    (hinj : Set.InjOn z ↑s) (hn : ∀ i ∈ s, 0 < n i) {c : ℝ}
    (hb : ∀ m : ℕ, 0 < m → AtLeast v c (∑ i ∈ s, (n i : K) * z i ^ m)) :
    ∀ i ∈ s, AtLeast v 0 (z i) := by
  intro i hi
  exact nonnegative_of_moment_bound hv ha s z (fun j => (n j : K)) hinj hb hi
    (Nat.cast_ne_zero.mpr (hn i hi).ne')

/-- In particular the weighted sum itself is integral. -/
theorem nat_weighted_sum_nonnegative (hv : NormalizedAt p v) (ha : Nonarch v)
    (s : Finset ι) (z : ι → K) (n : ι → ℕ)
    (hinj : Set.InjOn z ↑s) (hn : ∀ i ∈ s, 0 < n i) {c : ℝ}
    (hb : ∀ m : ℕ, 0 < m → AtLeast v c (∑ i ∈ s, (n i : K) * z i ^ m)) :
    AtLeast v 0 (∑ i ∈ s, (n i : K) * z i) := by
  apply Finset.sum_induction _ (AtLeast v 0) (ha 0) (Or.inl rfl)
  intro i hi
  have h := nat_weighted_nonnegative hv ha s z n hinj hn hb i hi
  rw [mul_comm]
  apply lower_bound (scale_bound hv h (n i : K))
  rw [hv.nat _ (hn i hi).ne', zero_add]
  exact Nat.cast_nonneg _

end NatWeights

section Powers

variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

private theorem trace_power_primary (g : Module.End K V) (μ : K)
    (hg : IsNilpotent (g - algebraMap K (Module.End K V) μ)) (m : ℕ) :
    LinearMap.trace K V (g ^ m) = (Module.finrank K V : K) * μ ^ m := by
  induction m with
  | zero => rw [pow_zero, pow_zero, mul_one, LinearMap.trace_one]
  | succ m ih =>
    rw [pow_succ, Module.End.mul_eq_comp,
      LinearMap.trace_comp_eq_mul_of_commute_of_isNilpotent μ ((Commute.refl g).pow_left m) hg,
      ih, pow_succ]
    ac_rfl

theorem support_finite (g : Module.End K V) :
    {μ : K | g.maxGenEigenspace μ ≠ ⊥}.Finite :=
  WellFoundedGT.finite_ne_bot_of_iSupIndep g.independent_maxGenEigenspace

/-- The finite set of roots, with any repetitions collected via their
generalized eigenspaces. -/
def modes (g : Module.End K V) : Finset K := (support_finite g).toFinset

theorem mem_modes_iff (g : Module.End K V) (μ : K) :
    μ ∈ modes g ↔ g.maxGenEigenspace μ ≠ ⊥ :=
  (support_finite g).mem_toFinset

theorem mode_dimension_pos (g : Module.End K V) :
    ∀ μ ∈ modes g, 0 < Module.finrank K (g.maxGenEigenspace μ) := by
  intro μ hμ
  exact Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr
    ((mem_modes_iff g μ).mp hμ))

variable [IsAlgClosed K]

/-- The expansion into distinct modes holds even for nondiagonalizable
operators, and for the zero-dimensional space. -/
theorem trace_power_eq_modes (g : Module.End K V) (m : ℕ) :
    LinearMap.trace K V (g^m) =
    ∑ μ ∈ modes g, (Module.finrank K (g.maxGenEigenspace μ) : K) * μ ^ m := by
  classical
  have hds := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    g.independent_maxGenEigenspace g.iSup_maxGenEigenspace_eq_top
  have hpres := g.mapsTo_maxGenEigenspace_of_comm ((Commute.refl g).pow_right m)
  rw [LinearMap.trace_eq_sum_trace_restrict' hds (support_finite g) hpres]
  refine Finset.sum_congr rfl (fun μ _ => ?_)
  have h := g.mapsTo_maxGenEigenspace_of_comm (Commute.refl g) μ
  rw [← Module.End.pow_restrict m h]
  exact trace_power_primary _ μ (g.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap μ) m

variable [CharZero K]

/-- If the positive power traces have a uniform lower valuation bound,
every generalized eigenvalue is integral. -/
theorem modes_nonnegative_of_trace_bound (hv : NormalizedAt p v) (ha : Nonarch v)
    (g : Module.End K V) {c : ℝ}
    (hb : ∀ m : ℕ, 0 < m → AtLeast v c (LinearMap.trace K V (g ^ m))) :
    ∀ μ ∈ modes g, AtLeast v 0 μ := by
  exact nat_weighted_nonnegative hv ha (modes g) id
    (fun μ => Module.finrank K (g.maxGenEigenspace μ)) (fun _ _ _ _ h => h)
    (mode_dimension_pos g) (c := c) (by simpa only [trace_power_eq_modes, id_eq] using hb)

/-- In particular, a nonzero eigenvalue has nonnegative finite valuation. -/
theorem eigenvalue_nonnegative_of_trace_bound (hv : NormalizedAt p v) (ha : Nonarch v)
    (g : Module.End K V) {c : ℝ}
    (hb : ∀ m : ℕ, 0 < m → AtLeast v c (LinearMap.trace K V (g ^ m)))
    {μ : K} (hμ : g.HasEigenvalue μ) (hne : μ ≠ 0) :
    0 ≤ v μ := by
  have hm : μ ∈ modes g := by
    apply (mem_modes_iff g μ).mpr
    intro h
    exact (Module.End.hasEigenvalue_iff.mp hμ) (bot_unique
      (Module.End.eigenspace_le_maxGenEigenspace.trans_eq h))
  exact (modes_nonnegative_of_trace_bound hv ha g hb μ hm).resolve_left hne

/-- The trace consequence used at a nonseparating cut. -/
theorem trace_nonnegative_of_uniform_bound (hv : NormalizedAt p v) (ha : Nonarch v)
    (g : Module.End K V) {c : ℝ}
    (hb : ∀ m : ℕ, 0 < m → AtLeast v c (LinearMap.trace K V (g ^ m))) :
    AtLeast v 0 (LinearMap.trace K V g) := by
  have h := nat_weighted_sum_nonnegative hv ha (modes g) id
    (fun μ => Module.finrank K (g.maxGenEigenspace μ)) (fun _ _ _ _ h => h)
    (mode_dimension_pos g) (c := c) (by simpa only [trace_power_eq_modes, id_eq] using hb)
  have h1 := trace_power_eq_modes g 1
  simp only [pow_one] at h1
  rwa [h1]

/-- The trace bound for the matrix of the cut endomorphism assumes a uniform lower bound
on the valuations of its power traces. -/
theorem matrix_trace_nonnegative_of_uniform_bound (hv : NormalizedAt p v) (ha : Nonarch v)
    {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n K) {c : ℝ}
    (hb : ∀ m : ℕ, 0 < m → AtLeast v c (Matrix.trace (A ^ m))) :
    AtLeast v 0 (Matrix.trace A) := by
  rw [← Matrix.trace_mulVecLin_eq]
  apply trace_nonnegative_of_uniform_bound hv ha _ (c := c)
  intro m hm
  rw [← Matrix.mulVecLin_pow, Matrix.trace_mulVecLin_eq]
  exact hb m hm

end Powers

end LeanK6.TracePairing
