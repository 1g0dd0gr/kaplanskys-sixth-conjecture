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

public import LeanK6.InvariantTensors.InvariantProjection.Mass
public import LeanK6.InvariantTensors.Contractions.Polar

/-!
# A common denominator estimate for determinant averaging

For a multi-index with total degree d r, append d² entries equal to one.
The new multinomial coefficient clears the normalized Fischer weight.
Thus we can use the same digit-sum bound as for polarization.
-/
@[expose] public section
noncomputable section
namespace LeanK6.InvariantProjection
open MvPolynomial LeanK6.IntegralTensors

theorem mass_factorials (d r : ℕ) :
    mass d r * (∏ i ∈ Finset.range d, (d-1-i).factorial) =
      ∏ i ∈ Finset.range d, (d-1-i+r).factorial := by
  induction r with
  | zero => simp [mass]
  | succ r ih =>
    rw [mass, mul_assoc, ih, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi => ?_
    have h := Finset.mem_range.mp hi
    rw [show d-1-i+r.succ = (d-1-i+r).succ by omega, Nat.factorial_succ]
    congr 1
    omega

theorem mass_dvd_factorial (d r : ℕ) :
    mass d r ∣ (d*r+d*d).factorial := by
  let a := fun i => d-1-i+r
  have h : (∑ i ∈ Finset.range d, a i) ≤ d*r+d*d := by
    calc
      _ ≤ ∑ _i ∈ Finset.range d, (r+d) :=
        Finset.sum_le_sum fun i _ => by dsimp [a]; omega
      _ = _ := by simp [mul_add]
  apply dvd_trans _ (Nat.factorial_dvd_factorial h)
  apply dvd_trans _ (Nat.prod_factorial_dvd_factorial_sum _ a)
  exact ⟨_, (mass_factorials d r).symm⟩

theorem weight_multiple (d r : ℕ) (m : Fin d × Fin d →₀ ℕ) (h : m.degree = d*r) :
    ∃ L : List ℕ, L.length = d*d + d*d ∧ L.sum = d*r + d*d ∧
      mass d r ∣ multinom L * weight m := by
  classical
  let S := (Finset.univ : Finset (Fin d × Fin d))
  let L := (S.toList.map m) ++ List.replicate (d*d) 1
  have hsum : L.sum = d*r + d*d := by
    have e : (S.toList.map m).sum = ∑ i, m i := (Polar.multinom_list (⇑m)).2.1
    unfold L
    rw [List.sum_append, e, ← Finsupp.degree_eq_sum, h]
    simp
  have hp : (L.map Nat.factorial).prod = weight m := by
    have e : ((S.toList.map m).map Nat.factorial).prod = weight m := by
      simpa only [S,weight,List.map_map,Finset.toList_toFinset,Function.comp_def] using
        (List.prod_toFinset (fun i => (m i).factorial) (Finset.nodup_toList S)).symm
    unfold L
    rw [List.map_append, List.prod_append, e]
    simp
  refine ⟨L, by simp [L, S], hsum, ?_⟩
  rw [← hp, multinom_factorial, hsum]
  exact mass_dvd_factorial _ _

theorem det_homogeneous (d : ℕ) (R : Type*) [CommRing R] :
    (Δ (Fin d) R).IsHomogeneous d := by
  rw [Δ, Matrix.det_apply']
  apply IsHomogeneous.sum
  intro σ _
  have h := IsHomogeneous.prod Finset.univ (fun i : Fin d => (X (σ i,i) : Poly (Fin d) R))
    (fun _ => 1) (fun i _ => isHomogeneous_X R _)
  simpa [generic] using h.C_mul ((σ.sign : ℤ) : R)

theorem weight_multiple_of_support (d r : ℕ) {R : Type*} [CommRing R]
    (m : Fin d × Fin d →₀ ℕ) (h : (Δ (Fin d) R ^ r).coeff m ≠ 0) :
    ∃ L : List ℕ, L.length = d*d + d*d ∧ L.sum = d*r + d*d ∧
      mass d r ∣ multinom L * weight m :=
  weight_multiple d r m (by
    by_contra hn
    exact h (((det_homogeneous d R).pow r).coeff_eq_zero hn))

end LeanK6.InvariantProjection

