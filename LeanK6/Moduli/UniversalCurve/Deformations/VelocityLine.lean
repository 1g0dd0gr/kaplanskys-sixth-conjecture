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

public import LeanK6.Moduli.UniversalCurve.Deformations.VelocityPoint
public import LeanK6.Moduli.UniversalCurve.Deformations.VelocityPolynomial

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 210000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open CategoryTheory CategoryTheory.Limits Opposite Algebraic.Fibered

namespace Models.Velocity

open Universal ProjectiveLine ProjectiveLine.Fixing

variable {K : Type} [Field K] [Algebra ℂ K] {A : SchemeOver}
variable {F : A ⟶ line (spec K)} (v : Velocity F)

section Constant

variable (l : line (spec K) ⟶ A) (b : Bool) (z : K)
variable (h : l ≫ F = proj (spec K) ≫ Geometry.constant (Universal.parameter b z))

include h in
theorem on_line (w : PLine K) :
    (Geometry.constant w ≫ l) ≫ F = Geometry.constant (Universal.parameter b z) := by
  rw [Category.assoc,h,← Category.assoc,Geometry.constant_base,Category.id_comp]

def along (w : PLine K) : K :=
  v.atPoint (Geometry.constant w ≫ l) b z (on_line l b z h w)

theorem along_polynomial (a : Bool) :
    ∃ p : Polynomial K, ∀ x : K, v.along l b z h (Universal.parameter a x) = p.eval x := by
  have k : (variablePoint K a ≫ l) ≫ F =
      (ofPair (origin (spec K)) (Universal.parameter b (Polynomial.C z))).val := by
    rw [Category.assoc,h,← Category.assoc,variable_base,Geometry.send_constant,parameter_map]
    rfl
  refine ⟨v.value _ _ _ _ k,fun x => ?_⟩
  exact v.sample _ b (Polynomial.C z) k x _ z _ (by
    rw [← Category.assoc,variable_point]) Polynomial.eval_C

theorem along_same [Infinite K] (x y : PLine K) :
    v.along l b z h x = v.along l b z h y := by
  obtain ⟨p,a⟩ := v.along_polynomial l b z h false
  obtain ⟨q,c⟩ := v.along_polynomial l b z h true
  have k (s t : K) (e : s*t = 1) : p.eval s = q.eval t := by
    rw [← a,← c,(mixed s t).mpr e]
  have t (w : PLine K) : v.along l b z h w = p.eval 0 := by
    rcases PLine.cases w with ⟨r,rfl⟩|rfl
    · exact (a r).trans (Polynomials.constant p q k r 0)
    exact (c 0).trans (Polynomials.overlap p q k 0 0).symm
  exact (t x).trans (t y).symm

end Constant

section Section

variable (l : line (spec K) ⟶ A) (h : l ≫ F = 𝟙 _)

include h in
theorem through (b : Bool) (z : K) :
    (Geometry.constant (Universal.parameter b z) ≫ l) ≫ F =
      Geometry.constant (Universal.parameter b z) := by
  rw [Category.assoc,h,Category.comp_id]

def onSection (b : Bool) (z : K) : K :=
  v.atPoint (Geometry.constant (Universal.parameter b z) ≫ l) b z (through l h b z)

theorem section_polynomial (b : Bool) :
    ∃ p : Polynomial K, ∀ x : K, v.onSection l h b x = p.eval x := by
  have k : (variablePoint K b ≫ l) ≫ F =
      (ofPair (origin (spec K)) (Universal.parameter b (Polynomial.X : Polynomial K))).val := by
    rw [Category.assoc,h,Category.comp_id]
    rfl
  refine ⟨v.value _ _ _ _ k,fun x => ?_⟩
  exact v.sample _ b Polynomial.X k x _ x _ (by
    rw [← Category.assoc,variable_point]) Polynomial.eval_X

theorem section_overlap (x y : K) (e : x*y = 1) :
    v.onSection l h false x + x ^ 2 * v.onSection l h true y = 0 := by
  let u := Geometry.constant (Universal.parameter false x) ≫ l
  let w := Geometry.constant (Universal.parameter true y) ≫ l
  have uw : u = w := by unfold u w; rw [(mixed x y).mpr e]
  have ux := through l h false x
  have wy := through l h true y
  have uy : u ≫ F = Geometry.constant (Universal.parameter true y) := by rw [uw]; exact wy
  exact (congrArg (fun a => v.onSection l h false x + x ^ 2 * a)
    (v.value_eq wy uy rfl uw.symm rfl)).trans (v.reciprocal u x y e ux uy)

theorem onSection_zero [Infinite K]
    (h0 : v.onSection l h false 0 = 0) (h1 : v.onSection l h false 1 = 0)
    (hi : v.onSection l h true 0 = 0) (b : Bool) (z : K) : v.onSection l h b z = 0 := by
  obtain ⟨p,a⟩ := v.section_polynomial l h false
  obtain ⟨q,c⟩ := v.section_polynomial l h true
  have k := Polynomials.zero p q (fun x y e => by
    rw [← a,← c]; exact v.section_overlap l h x y e)
    ((a 0).symm.trans h0) ((a 1).symm.trans h1) ((c 0).symm.trans hi)
  cases b
  · exact (a z).trans (k.1 z)
  exact (c z).trans (k.2 z)

end Section

end Models.Velocity

end LeanK6.Divisibility.RootAlgebra.Ratios
end
