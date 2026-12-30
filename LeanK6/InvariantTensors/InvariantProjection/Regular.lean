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

public import LeanK6.InvariantTensors.InvariantProjection.Projection
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Regular functions on one factor of the split group -/
@[expose] public section
noncomputable section
namespace LeanK6.InvariantProjection
open MvPolynomial LeanK6.IntegralTensors.Orbit

variable {p d : ℕ} [Fact p.Prime] {σ : Type*}
variable {O : Type*} [CommRing O] {ρ : O →+* PadicAlgCl p}
namespace Regular
variable {f h : Mat d (PadicAlgCl p) → (σ → PadicAlgCl p) → PadicAlgCl p}

theorem poly (ρ : O →+* PadicAlgCl p) (P : MvPolynomial σ O) : Regular ρ d (fun _ x => eval₂Hom ρ x P) :=
  ⟨0,C P,fun g _ x => by rw [test_C,pow_zero,one_mul]⟩

theorem const (ρ : O →+* PadicAlgCl p) (k : O) :
    Regular ρ d (fun _ (_ : σ → PadicAlgCl p) => ρ k) := by
  simpa only [eval₂Hom_C] using (poly ρ (d := d) (C k : MvPolynomial σ O))

theorem coord (ρ : O →+* PadicAlgCl p) (i : σ) :
    Regular ρ d (fun _ (x : σ → PadicAlgCl p) => x i) := by
  simpa only [eval₂Hom_X'] using (poly ρ (d := d) (X i : MvPolynomial σ O))

theorem add (hf : Regular ρ d f) (hh : Regular ρ d h) : Regular ρ d (fun g x => f g x + h g x) := by
  obtain ⟨r,P,hP⟩ := hf
  obtain ⟨s,Q,hQ⟩ := hh
  let D := Δ (Fin d) (MvPolynomial σ O)
  refine ⟨r+s, P * D ^ s + Q * D ^ r, fun g hg x => ?_⟩
  simp only [map_add,map_mul,map_pow,hP _ hg,hQ _ hg,D,test_det,pow_add]
  ring

theorem mul (hf : Regular ρ d f) (hh : Regular ρ d h) : Regular ρ d (fun g x => f g x * h g x) := by
  obtain ⟨r,P,hP⟩ := hf
  obtain ⟨s,Q,hQ⟩ := hh
  refine ⟨r+s, P * Q, fun g hg x => ?_⟩
  rw [map_mul,hP _ hg,hQ _ hg,pow_add]
  ring

theorem sum {ι : Type*} (S : Finset ι)
    {F : ι → Mat d (PadicAlgCl p) → (σ → PadicAlgCl p) → PadicAlgCl p}
    (hF : ∀ i, Regular ρ d (F i)) : Regular ρ d (fun g x => ∑ i ∈ S, F i g x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (poly ρ (0 : MvPolynomial σ O) (d := d))
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hF i).add ih

theorem prod {ι : Type*} (S : Finset ι)
    {F : ι → Mat d (PadicAlgCl p) → (σ → PadicAlgCl p) → PadicAlgCl p}
    (hF : ∀ i, Regular ρ d (F i)) : Regular ρ d (fun g x => ∏ i ∈ S, F i g x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (poly ρ (1 : MvPolynomial σ O) (d := d))
  | @insert i S hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hF i).mul ih

theorem forward (i j : Fin d) :
    Regular ρ d (fun g (_ : σ → PadicAlgCl p) => g i j) :=
  ⟨0,X (i,j),fun g _ x => by simp⟩

theorem backward (i j : Fin d) :
    Regular ρ d (fun g (_ : σ → PadicAlgCl p) => g⁻¹ i j) := by
  let M := generic (Fin d) (MvPolynomial σ O)
  refine ⟨1,M.adjugate i j,fun g hg x => ?_⟩
  have hM : (test ρ g x).mapMatrix M = g := by
    ext i j
    change test ρ g x (X (i,j)) = g i j
    simp
  have ha : g.adjugate = g.det • g⁻¹ := by
    calc
      _ = g⁻¹ * (g * g.adjugate) := by
        rw [← Matrix.mul_assoc,g.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hg),Matrix.one_mul]
      _ = _ := by rw [Matrix.mul_adjugate,Matrix.mul_smul,Matrix.mul_one]
  change (test ρ g x).mapMatrix M.adjugate i j = _
  rw [RingHom.map_adjugate,hM,ha,pow_one,Matrix.smul_apply,smul_eq_mul]

end Regular
end LeanK6.InvariantProjection
