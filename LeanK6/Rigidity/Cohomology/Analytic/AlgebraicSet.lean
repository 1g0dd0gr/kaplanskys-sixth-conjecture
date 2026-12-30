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

public import LeanK6.Rigidity.Cohomology.Sphere.Quotient
public import Mathlib.RingTheory.Nullstellensatz

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
The complex zero locus of any polynomial ideal, with its ordinary
subspace topology, identifies with the complex characters of the
quotient ring in the topology of pointwise evaluation. The map from
a zero is evaluation factored through the quotient.
-/

noncomputable section

namespace AnalyticPoints
open LeanK6.SphereDescent MvPolynomial

set_option maxHeartbeats 610000
set_option synthInstance.maxHeartbeats 88000
set_option synthInstance.maxSize 1900
set_option maxRecDepth 5100

variable {I : Type} (H : Ideal (MvPolynomial I ℂ))

def atZero (x : ↥(zeroLocus ℂ H)) : Character (MvPolynomial I ℂ ⧸ H) where
  __ := Ideal.Quotient.lift H (eval x.val) (fun p hp => x.property p hp)
  commutes' c := eval_C (f := x.val) c

theorem atZero_mk (x : ↥(zeroLocus ℂ H)) (p : MvPolynomial I ℂ) :
    atZero H x (Ideal.Quotient.mk H p) = eval x.val p := rfl

def coords (χ : Character (MvPolynomial I ℂ ⧸ H)) : I → ℂ :=
  fun i => χ (Ideal.Quotient.mk H (X i))

theorem eval_coords (χ : Character (MvPolynomial I ℂ ⧸ H)) :
    eval (coords H χ) = χ.toRingHom.comp (Ideal.Quotient.mk H) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    rw [eval_C]
    exact (χ.commutes c).symm
  · intro i
    rw [eval_X]
    rfl

def pointOfChar (χ : Character (MvPolynomial I ℂ ⧸ H)) : ↥(zeroLocus ℂ H) :=
  ⟨coords H χ, by
    intro p hp
    change eval (coords H χ) p = 0
    rw [eval_coords, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero]⟩

theorem point_atZero (x : ↥(zeroLocus ℂ H)) : pointOfChar H (atZero H x) = x := by
  apply Subtype.ext
  funext i
  exact eval_X (f := x.val) i

theorem atZero_point (χ : Character (MvPolynomial I ℂ ⧸ H)) : atZero H (pointOfChar H χ) = χ := by
  apply AlgHom.ext
  intro z
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [atZero_mk]
  exact DFunLike.congr_fun (eval_coords H χ) p

theorem continuous_eval_poly (p : MvPolynomial I ℂ) :
    Continuous (fun x : I → ℂ => eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [eval_C]
    exact continuous_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, eval_X]
    exact hp.mul (continuous_apply i)

theorem continuous_atZero : Continuous (atZero H) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro z
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact (continuous_eval_poly p).comp continuous_subtypeVal

theorem continuous_pointOfChar : Continuous (pointOfChar H) :=
  (show Continuous (coords H) from continuous_pi
    (fun i => char_eval_cont (Ideal.Quotient.mk H (X i)))).subtype_mk _

def zeroHomeo : ↥(zeroLocus ℂ H) ≃ₜ Character (MvPolynomial I ℂ ⧸ H) where
  toFun := atZero H
  invFun := pointOfChar H
  left_inv := point_atZero H
  right_inv := atZero_point H
  continuous_toFun := continuous_atZero H
  continuous_invFun := continuous_pointOfChar H

end AnalyticPoints
