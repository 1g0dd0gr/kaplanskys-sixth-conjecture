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

public import LeanK6.InvariantTensors.InvariantProjection.Lift
public import LeanK6.InvariantTensors.Contractions.BaseField

/-! # Power lifting over the original discrete valuation ring (§5.3) -/
@[expose] public section
noncomputable section
namespace LeanK6.IntegralTensors.Orbit
open LeanK6.InvariantProjection MvPolynomial

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra (Padic p) K]
    (ι : K →ₐ[Padic p] PadicAlgCl p)

/-- All weights of the projection are defined over the prime field. -/
theorem map_factor (d r : ℕ) (a : Fin d × Fin d →₀ ℕ) :
    ι (factor d r a K) = factor d r a (PadicAlgCl p) := by
  unfold factor
  rw [map_div₀,map_mul,map_natCast,map_natCast]
  have he := coeff_map ι.toRingHom (Δ (Fin d) K ^ r) a
  rw [map_pow,map_det_poly] at he
  rw [he]
  rfl

theorem clears_base (c : K) (hc : ι c ∉ integers p) :
    Clears (ι.toRingHom.comp (algebraMap (baseRing ι) K)) (ι c) := by
  intro d r
  obtain ⟨m,hm⟩ := clear_factor d r (ι c) hc
  refine ⟨m,fun a => ?_⟩
  let z := c⁻¹ ^ m * factor d (r*(m+1)) a K
  have hz : ι z = (ι c)⁻¹ ^ m * factor d (r*(m+1)) a (PadicAlgCl p) := by
    rw [show z = c⁻¹ ^ m * factor d (r*(m+1)) a K from rfl,
      map_mul,map_pow,map_inv₀,map_factor]
  have h₀ : z ∈ baseRing ι := by
    change ι z ∈ integers p
    rw [hz]
    exact hm a
  exact ⟨⟨z,h₀⟩,hz⟩

variable {I J : Type*} [Finite I] (d : I → ℕ) (s t : J → List I)
    (a : Coefficient d s t → K)

/-- Scalar case of power-reductivity on the orbit. The lift is a polynomial over O and the
exponent can be taken to be one. -/
theorem power_lift_base (P : MvPolynomial (Coefficient d s t) (baseRing ι))
    (c : K)
    (hP : ∀ g, IsGauge d g →
      eval₂Hom (ι.toRingHom.comp (algebraMap (baseRing ι) K))
        (transformed d s t (ι ∘ a) g) P = ι c) :
    ∃ (m : ℕ) (Q : MvPolynomial (Coefficient d s t) (baseRing ι)), 0 < m ∧
      (∀ (x : Coefficient d s t → PadicAlgCl p) g, IsGauge d g →
        eval₂Hom (ι.toRingHom.comp (algebraMap (baseRing ι) K)) (transformed d s t x g) Q =
          eval₂Hom (ι.toRingHom.comp (algebraMap (baseRing ι) K)) x Q) ∧
      (∀ g, IsGauge d g →
        eval₂Hom (ι.toRingHom.comp (algebraMap (baseRing ι) K))
          (transformed d s t (ι ∘ a) g) Q = (ι c)^m) := by
  by_cases hc : ι c ∈ integers p
  · refine ⟨1,C (⟨c,hc⟩ : baseRing ι),one_pos,fun _ _ _ => ?_,fun _ _ => ?_⟩
    · rw [eval₂Hom_C,eval₂Hom_C]
    · rw [eval₂Hom_C,pow_one]
      rfl
  obtain ⟨Q,hQ,he⟩ := lift_over_base p d s t (ι ∘ a) _ P (ι c) hc (clears_base ι c hc) hP
  exact ⟨1,Q,one_pos,hQ,fun g hg => (he g hg).trans (pow_one _).symm⟩

end LeanK6.IntegralTensors.Orbit
