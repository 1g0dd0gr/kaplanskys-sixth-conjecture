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

public import LeanK6.InvariantTensors.Contractions.Elementary
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.Algebra.MvPolynomial.Funext

/-!
# The split group in coordinates (§5.3)

Use an affine space of matrix entries and invert the product of the
determinants. This presents the product of general linear groups over
each of the base, fraction, and orbit coordinate rings.
-/
@[expose] public section
noncomputable section
namespace LeanK6.IntegralTensors.Orbit.Split
open MvPolynomial

variable {I : Type*} (d : I → ℕ) (R : Type*) [CommRing R]

abbrev Index := Σ i, Fin (d i) × Fin (d i)
abbrev Polys := MvPolynomial (Index d) R

def matrix (i : I) : Matrix (Fin (d i)) (Fin (d i)) (Polys d R) :=
  Matrix.of fun a b => X ⟨i,a,b⟩

variable [Fintype I]

def denominator : Polys d R := ∏ i, (matrix d R i).det

abbrev Coord := Localization.Away (denominator d R)

def inc : R →+* Coord d R := (algebraMap (Polys d R) (Coord d R)).comp C

def universal (i : I) := (algebraMap (Polys d R) (Coord d R)).mapMatrix (matrix d R i)

theorem det_unit (i : I) : IsUnit (universal d R i).det := by
  rw [universal,← RingHom.map_det]
  exact IsLocalization.Away.isUnit_of_dvd (denominator d R)
    (Finset.dvd_prod_of_mem (fun j => (matrix d R j).det) (Finset.mem_univ i))

def entries (a : GaugeIndex d) : Coord d R :=
  let M := universal d R a.1
  (if a.2.1 then M else M⁻¹) a.2.2.1 a.2.2.2

variable {R} {S K : Type*} [CommRing S] [Field K]

theorem specializing (f : Coord d R →+* K) : IsGauge d (f ∘ entries d R) := by
  intro i b
  cases b
  · change f.mapMatrix (universal d R i)⁻¹ * f.mapMatrix (universal d R i) = 1
    rw [← map_mul,Matrix.nonsing_inv_mul _ (det_unit d R i),map_one]
  · change f.mapMatrix (universal d R i) * f.mapMatrix (universal d R i)⁻¹ = 1
    rw [← map_mul,Matrix.mul_nonsing_inv _ (det_unit d R i),map_one]

omit [Fintype I] in
def forward (g : GaugeIndex d → S) (i : Index d) : S := g ⟨i.1,true,i.2⟩

omit [Fintype I] in
theorem eval_matrix (φ : R →+* K) (g : GaugeIndex d → K) (i : I) :
    (eval₂Hom φ (forward d g)).mapMatrix (matrix d R i) = matrixAt d g i true := by
  ext a b
  change eval₂Hom φ (forward d g) (X ⟨i,a,b⟩) = _
  rw [eval₂Hom_X']
  rfl

theorem eval_denominator (φ : R →+* K) (g : GaugeIndex d → K) :
    eval₂Hom φ (forward d g) (denominator d R) = ∏ i, (matrixAt d g i true).det := by
  simp only [denominator,map_prod,RingHom.map_det,eval_matrix]

theorem denominator_ne_zero (R : Type*) [CommRing R] [Nontrivial R] :
    denominator d R ≠ 0 := by
  let e : Index d → R := fun i => (1 : Matrix (Fin (d i.1)) (Fin (d i.1)) R) i.2.1 i.2.2
  have hM (i) : (eval e).mapMatrix (matrix d R i) = 1 := by
    ext a b
    change eval e (X ⟨i,a,b⟩) = _
    rw [eval_X]
  have h : eval e (denominator d R) = 1 := by
    simp only [denominator,map_prod,RingHom.map_det,hM,Matrix.det_one,Finset.prod_const_one]
  intro he
  rw [he,map_zero] at h
  exact zero_ne_one h

theorem domain (R : Type*) [CommRing R] [IsDomain R] : IsDomain (Coord d R) :=
  Localization.Away.isDomain (denominator_ne_zero d R)

theorem inc_injective (R : Type*) [CommRing R] [IsDomain R] :
    Function.Injective (inc d R) :=
  (IsLocalization.injective (Coord d R)
    (powers_le_nonZeroDivisors_of_noZeroDivisors (denominator_ne_zero d R))).comp
    (MvPolynomial.C_injective _ _)

theorem eval_unit (φ : R →+* K) (g : GaugeIndex d → K) (hg : IsGauge d g) :
    IsUnit (eval₂Hom φ (forward d g) (denominator d R)) := by
  rw [eval_denominator,isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => (of_pack d hg).1 i)

def point (φ : R →+* K) (g : GaugeIndex d → K) (hg : IsGauge d g) : Coord d R →+* K :=
  IsLocalization.Away.lift _ (eval_unit d φ g hg)

@[simp] theorem point_poly (φ : R →+* K) (g : GaugeIndex d → K) (hg : IsGauge d g)
    (P : Polys d R) :
    point d φ g hg (algebraMap (Polys d R) _ P) = eval₂Hom φ (forward d g) P :=
  IsLocalization.Away.lift_eq _ _ _

@[simp] theorem point_inc (φ : R →+* K) (g : GaugeIndex d → K) (hg : IsGauge d g) (x : R) :
    point d φ g hg (inc d R x) = φ x := by
  rw [inc,RingHom.comp_apply,point_poly,eval₂Hom_C]

theorem point_entries (φ : R →+* K) (g : GaugeIndex d → K) (hg : IsGauge d g) :
    point d φ g hg ∘ entries d R = g := by
  let f := point d φ g hg
  have hf : IsGauge d (f ∘ entries d R) := specializing d f
  have he : (fun i => matrixAt d (f ∘ entries d R) i true) = fun i => matrixAt d g i true := by
    funext i
    ext u v
    change point d φ g hg (algebraMap (Polys d R) _ (X ⟨i,u,v⟩)) = _
    rw [point_poly,eval₂Hom_X']
    rfl
  exact (of_pack d hf).2.symm.trans ((congrArg (pack d) he).trans (of_pack d hg).2)

end LeanK6.IntegralTensors.Orbit.Split
