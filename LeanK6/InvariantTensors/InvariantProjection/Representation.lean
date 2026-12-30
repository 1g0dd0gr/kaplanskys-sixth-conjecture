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

public import LeanK6.InvariantTensors.InvariantProjection.Regular
public import LeanK6.InvariantTensors.Contractions.Elementary

/-! # Regularity of the mixed tensor representation over the valuation ring -/
@[expose] public section
noncomputable section
namespace LeanK6.IntegralTensors.Orbit
open LeanK6.InvariantProjection MvPolynomial

variable {I J σ : Type*} [DecidableEq I] {p : ℕ} [Fact p.Prime]
    {O : Type*} [CommRing O] (ρ : O →+* PadicAlgCl p)
    (d : I → ℕ) (s t : J → List I)

theorem regular_entry (i j : I) (b : Bool) (u v : Fin (d j)) :
    Regular ρ (d i) (fun g (_ : σ → PadicAlgCl p) =>
      matrixAt d (factorGauge d i g) j b u v) := by
  by_cases h : j = i
  · subst j
    cases b
    · simp only [factorGauge,pack_backward,atColor_here]
      exact Regular.backward u v
    · simp only [factorGauge,pack_forward,atColor_here]
      exact Regular.forward u v
  have h1 (g : Mat (d i) (PadicAlgCl p)) :
      matrixAt d (factorGauge d i g) j b = 1 := by
    cases b <;> simp only [factorGauge,pack_backward,pack_forward,atColor_away d h,inv_one]
  simp only [h1,Matrix.one_apply]
  split
  · simpa using (Regular.poly ρ (1 : MvPolynomial σ O) (d := d i))
  · simpa using (Regular.poly ρ (0 : MvPolynomial σ O) (d := d i))

theorem regular_tensor (i : I) (k : Coefficient d s t) :
    Regular ρ (d i) (fun g (x : Coefficient d s t → PadicAlgCl p) =>
      transformed d s t x (factorGauge d i g) k) := by
  unfold transformed
  dsimp only
  apply Regular.sum
  intro u
  apply Regular.sum
  intro v
  apply Regular.mul
  · apply Regular.mul
    · apply Regular.prod
      intro l
      exact regular_entry ρ d i _ _ _ _
    · exact Regular.coord ρ _
  · apply Regular.prod
    intro l
    exact regular_entry ρ d i _ _ _ _

theorem regular_representation (i : I) (P : MvPolynomial (Coefficient d s t) O) :
    Regular ρ (d i) (fun g (x : Coefficient d s t → PadicAlgCl p) =>
      eval₂Hom ρ (transformed d s t x (factorGauge d i g)) P) := by
  induction P using MvPolynomial.induction_on with
  | C r =>
    simp only [eval₂Hom_C]
    exact Regular.const ρ r
  | add P Q hP hQ =>
    simp only [map_add]
    exact hP.add hQ
  | mul_X P k hP =>
    simp only [map_mul]
    apply hP.mul
    simpa only [eval₂Hom_X'] using regular_tensor ρ d s t i k

end LeanK6.IntegralTensors.Orbit
