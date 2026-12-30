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

public import LeanK6.Moduli.UniversalCurve.Contractions.ContractionLine

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 8400
set_option maxRecDepth 4700

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open CategoryTheory Opposite Algebraic.Fibered

namespace Contraction

open Polynomial

variable {K U : Type} [Field K] [CommRing U] [Algebra K U]

namespace LineChart

variable {x : U} {f : K[X]}

theorem exists_point (h : LineChart x f) {t : K} (e : f.eval t ≠ 0) :
    ∃ j : U →ₐ[K] K, j x = t := by
  let := (aeval (R:=K) x).toRingHom.toAlgebra
  have : IsLocalization.Away f U := h
  have hf : IsUnit ((evalRingHom t) f) := isUnit_iff_ne_zero.mpr e
  let g : U →+* K := IsLocalization.Away.lift f hf
  have hg (p : K[X]) : g (aeval x p) = p.eval t :=
    IsLocalization.Away.lift_eq f hf p
  have hc (c : K) : g (algebraMap K U c) = algebraMap K K c := by
    rw [← aeval_C,hg,eval_C]
    rfl
  exact ⟨{ __ := g, commutes' := hc },by change g x = t; rw [← aeval_X (R:=K) x,hg,eval_X]⟩

theorem point_or_unit (h : LineChart x f) (t : K) :
    (∃ j : U →ₐ[K] K, j x = t) ∨ IsUnit (x - algebraMap K U t) := by
  by_cases e : f.eval t = 0
  · have g := isUnit_of_dvd_unit (map_dvd (aeval x)
      (show X - C t ∣ f from dvd_iff_isRoot.mpr e)) h.unit
    rw [map_sub,aeval_X,aeval_C] at g
    exact .inr g
  exact .inl (h.exists_point e)

theorem reciprocal_or_unit (h : LineChart x f) (t : K) :
    (∃ j : U →ₐ[K] K, t * j x = 1) ∨ IsUnit (1 - algebraMap K U t * x) := by
  by_cases k : t = 0
  · exact .inr (by simp [k])
  rcases h.point_or_unit t⁻¹ with ⟨j,hj⟩ | h'
  · exact .inl ⟨j,by rw [hj,mul_inv_cancel₀ k]⟩
  have u := ((isUnit_iff_ne_zero.mpr k).map (algebraMap K U)).mul h'
  rw [mul_sub,← map_mul,mul_inv_cancel₀ k,map_one] at u
  exact .inr (by simpa only [neg_sub] using u.neg)

end LineChart

end Contraction

end LeanK6.Divisibility.RootAlgebra.Ratios
end
