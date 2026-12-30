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

public import LeanK6.Divisibility.PrimeValuations.Spectrum
public import LeanK6.Divisibility.PartialTraces.ExactTrace

public section

/-! # Applying bounded powers to the eigenvector of §7.2 -/

namespace LeanK6.TracePairing
open Matrix LeanK6.PartialTrace
variable {K : Type*} [Field K] {p : ℕ} {v : K → ℝ}
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For an endomorphism in the bounded unit ball, all its powers have
bounded entries in the original basis. -/
theorem bounded_matrix_entries (hv : NormalizedAt p v) (ha : Nonarch v)
    {T : Matrix ι ι K} (hT : InBoundedMonoid v T) (i j : ι) :
    ∃ c : ℝ, ∀ m : ℕ, AtLeast v c ((T ^ m) i j) := by
  let f : Matrix ι ι K →ₗ[K] K :=
    { toFun := fun A => A i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  obtain ⟨c,hc⟩ := bounded_linear_powers hv ha hT f
  exact ⟨c, fun m => Or.inr (hc m)⟩

/-- The same action F supplies both the bounded powers and the
eigenvector. The norm is required only on eligible morphisms. -/
theorem bound_at_prime [CharZero K] {B : Type*} [Fintype B] [DecidableEq B]
    {F : (ι × ι) → (ι × ι) → Matrix B B K}
    {N d : ℕ} (hN : N ≠ 0) (hd : d ≠ 0)
    (hv : NormalizedAt p v) (ha : Nonarch v) (hval : ∀ t, ∃ x : K, x ≠ 0 ∧ v x = t)
    (C : Controlled v F)
    (e : ∃ x : ι × ι → K, x ≠ 0 ∧ bent F *ᵥ x = ((N : K) / (d : K)) • x) :
    d.factorization p ≤ N.factorization p := by
  obtain ⟨x,hx,hTx⟩ := e
  have hr : (N : K) / (d : K) ≠ 0 :=
    div_ne_zero (Nat.cast_ne_zero.mpr hN) (Nat.cast_ne_zero.mpr hd)
  have b := C.exact_bounded hv hval
  have le := eigenvalue_nonnegative hv ha (bounded_matrix_entries hv ha b) hr hx hTx
  rw [hv.ratio hN hd, sub_nonneg] at le
  exact Nat.cast_le.mp le

end LeanK6.TracePairing
