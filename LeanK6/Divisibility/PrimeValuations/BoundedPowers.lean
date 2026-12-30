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

public import LeanK6.Divisibility.PrimeValuations.ValuationConclusion

@[expose] public section

/-!
# A multiplicatively closed bounded set controls every power

The topology of a split valued norm is used only through containment of
the unit ball in a finite integral span.  No division by a multiplicity or
assumption on a specific matrix coefficient is needed for this implication.
-/

namespace LeanK6.TracePairing

variable {K A : Type*} [Field K] [AddCommMonoid A] [Module K A] [Monoid A]
variable {p : ℕ} {v : K → ℝ}

/-- The finite part of the valuation is only meaningful on nonzero elements. -/
def AtLeast (v : K → ℝ) (c : ℝ) (x : K) : Prop := x = 0 ∨ c ≤ v x

/-- Non-Archimedean triangle inequality, in lower-bound form. -/
def Nonarch (v : K → ℝ) : Prop :=
  ∀ c : ℝ, ∀ x y : K, AtLeast v c x → AtLeast v c y → AtLeast v c (x+y)

/-- A multiplicatively closed unit ball contained in a finite integral span.
This need not be a free lattice over a discrete valuation ring. -/
def InBoundedMonoid (v : K → ℝ) (T : A) : Prop :=
  ∃ S : Submonoid A, T ∈ S ∧
    ∃ (n : ℕ) (B : Fin n → A), ∀ a ∈ S, ∃ t : Fin n → K,
      (∀ i, AtLeast v 0 (t i)) ∧ a = ∑ i, t i • B i

/-- A norm as in §6.1 suffices. For this step one needs only the
nonnegative half of the coordinate bounds in one orthonormal basis,
together with superadditivity for composition. -/
theorem inBoundedMonoid_of_norm (s : A → WithTop ℝ)
    (h1 : 0 ≤ s 1) (hm : ∀ x y, s x + s y ≤ s (x*y))
    {n : ℕ} (B : Module.Basis (Fin n) K A)
    (hb : ∀ x, 0 ≤ s x → ∀ i, AtLeast v 0 (B.repr x i))
    {T : A} (hT : 0 ≤ s T) :
    InBoundedMonoid v T := by
  let S : Submonoid A :=
    { carrier := {x | 0 ≤ s x}
      one_mem' := h1
      mul_mem' := fun {x y} hx hy => (add_nonneg hx hy).trans (hm x y) }
  refine ⟨S,hT,n,B,?_⟩
  intro x hx
  exact ⟨fun i => B.repr x i, hb x hx, (B.sum_repr x).symm⟩

theorem bounded_linear_powers (hv : NormalizedAt p v) (ha : Nonarch v)
    {T : A} (hT : InBoundedMonoid v T) (f : A →ₗ[K] K) :
    ∃ c : ℝ, ∀ m : ℕ, c ≤ v (f (T^m)) := by
  obtain ⟨S, hS, n, B, hB⟩ := hT
  obtain ⟨c,hc⟩ := (Set.finite_range (fun i => v (f (B i)))).bddBelow
  refine ⟨min (v 0) c, fun m => ?_⟩
  obtain ⟨t, ht, eq⟩ := hB (T^m) (S.pow_mem hS m)
  have hm : AtLeast v c (f (T ^ m)) := by
    rw [eq, map_sum]
    apply Finset.sum_induction _ (AtLeast v c) (ha c) (Or.inl rfl)
    intro i _
    rw [map_smul, smul_eq_mul]
    by_cases hti : t i = 0
    · exact Or.inl (by rw [hti, zero_mul])
    by_cases hBi : f (B i) = 0
    · exact Or.inl (by rw [hBi, mul_zero])
    right
    rw [hv.mul _ _ hti hBi]
    have hi : c ≤ v (f (B i)) := hc (Set.mem_range_self i)
    exact hi.trans (le_add_of_nonneg_left ((ht i).resolve_left hti))
  rcases hm with h0 | hc'
  · rw [h0]
    exact min_le_left _ _
  · exact (min_le_right _ _).trans hc'

section Pair
variable {I : Type*} {M : I → Type*} [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)]

/-- The preceding general lemma controls an entry on any chosen block. -/
theorem bounded_pair_entry (hv : NormalizedAt p v) (ha : Nonarch v)
    {T : PairBlocks M K} (hT : InBoundedMonoid v T)
    (J : I) (a : M J) :
    ∃ c : ℝ, ∀ m : ℕ, c ≤ v ((T J J ^ m) (a,a) (a,a)) := by
  let f : PairBlocks M K →ₗ[K] K :=
    { toFun := fun X => X J J (a,a) (a,a)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  obtain ⟨c,hc⟩ := bounded_linear_powers hv ha hT f
  refine ⟨c, fun m => ?_⟩
  have h := hc m
  change c ≤ v ((T ^ m) J J (a,a) (a,a)) at h
  simpa only [Pi.pow_apply] using h

/-- The weighted trace test and a finite presentation of a multiplicatively
closed set containing T yield the local inequality. They also give the
power-entry bound of `BlockData`. -/
theorem factorization_le_of_integral [CharZero K] [Fintype I] [DecidableEq I]
    {N : ℕ} {w : I → ℕ} (hN : N ≠ 0) (J : I) (a : M J) (hd : w J ≠ 0)
    {T : PairBlocks M K} (h : HasTraceIdentity (N : K) (fun i => (w i : K)) T)
    (hv : NormalizedAt p v) (ha : Nonarch v) (hT : InBoundedMonoid v T) :
    (w J).factorization p ≤ N.factorization p :=
  valuation_le_of_power_bound hv hN hd (restrict_diagonal h J) a
    (bounded_pair_entry hv ha hT J a)

end Pair

end LeanK6.TracePairing
