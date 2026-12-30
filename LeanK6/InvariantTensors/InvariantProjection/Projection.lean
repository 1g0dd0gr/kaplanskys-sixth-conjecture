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

public import LeanK6.InvariantTensors.InvariantProjection.Mean
public import LeanK6.InvariantTensors.InvariantProjection.Clear

/-!
# An integral invariant via determinant projection

A polynomial in matrix entries with coefficients in the integral
coordinate ring represents a regular function on a general linear
group after division by a power of the determinant.
-/
@[expose] public section
noncomputable section
namespace LeanK6.InvariantProjection
open MvPolynomial LeanK6.IntegralTensors.Orbit

variable {p d : ℕ} [Fact p.Prime] {σ : Type*}

theorem mean_map {K A : Type*} [Field K] [CommRing A]
    (n : ℕ) (φ : A →+* K) (F : Poly (Fin d) A) :
    mean n (MvPolynomial.map φ F) =
      ∑ m ∈ F.support, factor d n m K * φ (F.coeff m) := by
  classical
  rw [mean, pair, Finsupp.sum, div_eq_mul_inv, Finset.sum_mul]
  change (∑ m ∈ (MvPolynomial.map φ F).support,
    (weight m : K) * (MvPolynomial.map φ F).coeff m * (Δ (Fin d) K ^ n).coeff m *
      (mass d n : K)⁻¹) = _
  rw [Finset.sum_subset (support_map_subset φ F)
    (fun m _ hm => by rw [notMem_support_iff.mp hm]; simp)]
  exact Finset.sum_congr rfl fun m _ => by rw [coeff_map, factor]; ring

variable {O : Type*} [CommRing O] (ρ : O →+* PadicAlgCl p)

/-- A power of a nonintegral constant clears the denominators of the normalized functional
over the ring of definition. -/
def Clears (c : PadicAlgCl p) : Prop :=
  ∀ d r : ℕ, ∃ m : ℕ, ∀ a : Fin d × Fin d →₀ ℕ,
    c⁻¹ ^ m * factor d (r * (m+1)) a (PadicAlgCl p) ∈ ρ.range

theorem clears_closure (c : PadicAlgCl p) (hc : c ∉ integers p) :
    Clears (integers p).subtype c := by
  intro d r
  obtain ⟨m,h⟩ := clear_factor d r c hc
  exact ⟨m,fun a => ⟨⟨_,h a⟩,rfl⟩⟩

/-- Evaluation first in the tensor coordinates and then in the matrix. -/
def test (g : Mat d (PadicAlgCl p)) (x : σ → PadicAlgCl p) :
    Poly (Fin d) (MvPolynomial σ O) →+* PadicAlgCl p :=
  (value g).comp (MvPolynomial.map (eval₂Hom ρ x))

@[simp] theorem test_X (g : Mat d (PadicAlgCl p)) (x : σ → PadicAlgCl p)
    (i : Fin d × Fin d) : test ρ g x (X i) = g i.1 i.2 := by simp [test,value]

@[simp] theorem test_C (g : Mat d (PadicAlgCl p)) (x : σ → PadicAlgCl p)
    (P : MvPolynomial σ O) : test ρ g x (C P) = eval₂Hom ρ x P := by simp [test,value]

theorem test_det (g : Mat d (PadicAlgCl p)) (x : σ → PadicAlgCl p) :
    test ρ g x (Δ (Fin d) (MvPolynomial σ O)) = g.det := by
  rw [test, RingHom.comp_apply, map_det_poly]
  exact eval_det g

/-- For the numerator F and determinant exponent r, powers and
denominator clearing give an integral polynomial in the tensor
coordinates. This construction does not require any orbit assumptions. -/
theorem integral_projection (r : ℕ) (c : PadicAlgCl p) (hc : Clears ρ c)
    (F : Poly (Fin d) (MvPolynomial σ O)) :
    ∃ (m : ℕ) (Q : MvPolynomial σ O), ∀ x,
      eval₂Hom ρ x Q = c⁻¹ ^ m * mean (r * (m+1))
        (MvPolynomial.map (eval₂Hom ρ x) (F ^ (m+1))) := by
  obtain ⟨m,h⟩ := hc d r
  let W := F ^ (m+1)
  choose w hw using h
  refine ⟨m, ∑ a ∈ W.support, C (w a) * W.coeff a, fun x => ?_⟩
  rw [map_sum, mean_map, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [map_mul, ← mul_assoc]
  congr 1
  rw [eval₂Hom_C,hw]

/-- A regular scalar-valued function on a GL factor, with integral
coefficients in the tensor variables. -/
def Regular (d : ℕ) (f : Mat d (PadicAlgCl p) → (σ → PadicAlgCl p) → PadicAlgCl p) : Prop :=
  ∃ (r : ℕ) (F : Poly (Fin d) (MvPolynomial σ O)), ∀ g, g.det ≠ 0 → ∀ x,
    test ρ g x F = g.det ^ r * f g x

/-- The integral projection remembers the value of any constant orbit
function, and depends only on the restriction to the invertible matrices.
The last clause is right-translation invariance. -/
theorem average_of_regular (c : PadicAlgCl p) (hc : c ∉ integers p) (hρ : Clears ρ c)
    (f : Mat d (PadicAlgCl p) → (σ → PadicAlgCl p) → PadicAlgCl p)
    (hf : Regular ρ d f) :
    ∃ Q : MvPolynomial σ O,
      (∀ x, (∀ g, g.det ≠ 0 → f g x = c) → eval₂Hom ρ x Q = c) ∧
      ∀ x y (h : Mat d (PadicAlgCl p)), h.det ≠ 0 →
        (∀ g, g.det ≠ 0 → f (g*h) x = f g y) → eval₂Hom ρ x Q = eval₂Hom ρ y Q := by
  obtain ⟨r,F,hF⟩ := hf
  obtain ⟨m,Q,hQ⟩ := integral_projection ρ r c hρ F
  let P (x : σ → PadicAlgCl p) := MvPolynomial.map (eval₂Hom ρ x) (F ^ (m+1))
  have he (g : Mat d (PadicAlgCl p)) (hg : g.det ≠ 0) (x) :
      value g (P x) = g.det ^ (r * (m+1)) * f g x ^ (m+1) := by
    change test ρ g x (F ^ (m+1)) = _
    rw [map_pow, hF g hg, mul_pow, pow_mul]
  refine ⟨Q, ?_, ?_⟩
  · intro x hx
    rw [hQ, mean_constant _ (P x) (c ^ (m+1)) (fun g hg => by rw [he g hg, hx g hg])]
    have hne : c ≠ 0 := fun h => hc (h.symm ▸ (integers p).zero_mem)
    rw [pow_succ, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hne, one_pow, one_mul]
  · intro x y h hh hxy
    rw [hQ, hQ]
    apply congrArg (c⁻¹ ^ m * ·)
    apply mean_right _ (P x) (P y) h hh
    intro g hg
    rw [he _ (by rw [Matrix.det_mul]; exact mul_ne_zero hg hh), he g hg,
      hxy g hg, Matrix.det_mul, mul_pow]
    ring

end LeanK6.InvariantProjection

