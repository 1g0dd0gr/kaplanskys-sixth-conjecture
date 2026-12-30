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
public import LeanK6.InvariantTensors.InvariantProjection.Denominator

/-! # Clearing the normalized integral projection by a power of a scalar -/
@[expose] public section
noncomputable section
namespace LeanK6.InvariantProjection
open MvPolynomial LeanK6.IntegralTensors LeanK6.IntegralTensors.Orbit
open LeanK6.GroundField LeanK6.TracePairing

variable {p : ℕ} [hp : Fact p.Prime]

theorem map_det_poly (d : ℕ) {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    MvPolynomial.map φ (Δ (Fin d) R) = Δ (Fin d) S := by
  unfold Δ
  rw [RingHom.map_det]
  congr 1
  apply Matrix.ext
  intro i j
  change MvPolynomial.map φ (X (i,j)) = X (i,j)
  rw [map_X]

theorem integral_det_coeff (p d n : ℕ) [Fact p.Prime] (a : Fin d × Fin d →₀ ℕ) :
    (Δ (Fin d) (PadicAlgCl p) ^ n).coeff a ∈ integers p := by
  rw [← map_det_poly d (integers p).subtype, ← map_pow, coeff_map]
  exact ((Δ (Fin d) (integers p) ^ n).coeff a).property

/-- One coefficient of the projection, as a functional on monomials. -/
def factor (d n : ℕ) (a : Fin d × Fin d →₀ ℕ) (K : Type*) [Field K] : K :=
  (weight a : K) * (Δ (Fin d) K ^ n).coeff a / mass d n

theorem factor_cost (p d n : ℕ) [Fact p.Prime] (a : Fin d × Fin d →₀ ℕ) :
    PolarEntry (finiteValue p) (d*d+d*d) (d*n+d*d) (factor d n a (PadicAlgCl p)) := by
  by_cases he : (Δ (Fin d) (PadicAlgCl p) ^ n).coeff a = 0
  · exact ⟨[], by simp, by simp, Or.inl (by simp [factor,he])⟩
  obtain ⟨L,hL,hs,k,hk⟩ := weight_multiple_of_support d n a he
  refine ⟨L,hL.le,hs.le,?_⟩
  have hn : (mass d n : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.mpr (mass_pos _ _).ne'
  rw [factor, ← mul_div_assoc, ← mul_assoc, ← Nat.cast_mul, hk, Nat.cast_mul,
    mul_assoc, mul_div_cancel_left₀ _ hn]
  exact integral_product (finiteValue_normalized p)
    (integral_nat (finiteValue_normalized p) _)
    ((LeanK6.IntegralTensors.local_iff p _).mp ((integral_iff p _).mp (integral_det_coeff p d n a)))

/-- The exponent m is uniform in the monomial. Projection of the power
m+1 followed by multiplication by c⁻ᵐ will still have value c. -/
theorem clear_factor (d r : ℕ) (c : PadicAlgCl p) (hc : c ∉ integers p) :
    ∃ m : ℕ, ∀ a : Fin d × Fin d →₀ ℕ,
      c⁻¹ ^ m * factor d (r * (m+1)) a (PadicAlgCl p) ∈ integers p := by
  have hv := finiteValue_normalized p
  have hn : c ≠ 0 := fun h => hc (h.symm ▸ (integers p).zero_mem)
  have hlt : finiteValue p c < 0 := lt_of_not_ge fun h =>
    hc ((integral_iff p _).mpr ((LeanK6.IntegralTensors.local_iff p _).mpr (Or.inr h)))
  have hinv : 0 < finiteValue p c⁻¹ := by
    have e := hv.mul c c⁻¹ hn (inv_ne_zero hn)
    have h₁ : finiteValue p 1 = 0 := by simpa using hv.nat 1 one_ne_zero
    rw [mul_inv_cancel₀ hn, h₁] at e
    linarith
  let D := d * r * 2 + d * d
  obtain ⟨m,hm,hlog⟩ := beats_log hp.out (d*d+d*d) D hinv
  have hdeg : d * (r * (m+1)) + d*d ≤ m*D := by
    calc
      _ ≤ d * (r * (m+m)) + d*d*m := by
        apply Nat.add_le_add (Nat.mul_le_mul_left d (Nat.mul_le_mul_left r (Nat.add_le_add (le_refl m) hm)))
        exact Nat.le_mul_of_pos_right _ hm
      _ = _ := by unfold D; ring
  refine ⟨m, fun a => ?_⟩
  rw [integral_iff, LeanK6.IntegralTensors.local_iff]
  let y := factor d (r * (m+1)) a (PadicAlgCl p)
  by_cases hy : y = 0
  · exact Or.inl (mul_eq_zero_of_right _ hy)
  have h := factor_cost p d (r * (m+1)) a
  have hh : PolarEntry (finiteValue p) (d*d+d*d) (m*D) y := by
    obtain ⟨L,h₁,h₂,h₃⟩ := h
    exact ⟨L,h₁,h₂.trans hdeg,h₃⟩
  have hl := (hh.lower hv).resolve_left hy
  right
  rw [hv.mul _ _ (pow_ne_zero m (inv_ne_zero hn)) hy, hv.pow (inv_ne_zero hn)]
  change 0 ≤ (m : ℝ) * finiteValue p c⁻¹ + finiteValue p y
  linarith

end LeanK6.InvariantProjection

