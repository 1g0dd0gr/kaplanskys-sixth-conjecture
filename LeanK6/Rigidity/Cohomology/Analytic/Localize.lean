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

public import LeanK6.Rigidity.Cohomology.Analytic.Chart
public import LeanK6.Rigidity.Cohomology.Sphere.Quotient
public import Mathlib.RingTheory.Localization.Away.Basic

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
Characters on a principal open lift continuously to the localization.
Continuity is ordinary continuity with respect to evaluation at each
element of the coordinate ring.
-/

noncomputable section

namespace AnalyticPoints
open AlgebraicGeometry CategoryTheory LeanK6.SphereDescent

set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 98000
set_option synthInstance.maxSize 2700
set_option maxRecDepth 5000

variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]

theorem continuous_precomp (g : B →ₐ[ℂ] A) :
    Continuous (fun x : Character A => x.comp g) :=
  continuous_induced_rng.mpr (continuous_pi fun b => char_eval_cont (g b))

def principal (a : A) : Set (Character A) := {x | x a ≠ 0}

theorem principal_open (a : A) : IsOpen (principal a) :=
  isOpen_ne_fun (char_eval_cont a) continuous_const

def localChar (a : A) (x : ↥(principal a)) : Character (Localization.Away a) :=
  IsLocalization.Away.liftAlgHom a (f := x.val) (isUnit_iff_ne_zero.mpr x.property)

theorem localChar_algebraMap (a : A) (x : ↥(principal a)) (b : A) :
    localChar a x (algebraMap A (Localization.Away a) b) = x.val b := by
  simp [localChar]

theorem continuous_localChar (a : A) : Continuous (localChar a) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro z
  obtain ⟨n, b, e⟩ := IsLocalization.Away.surj a z
  have w : ∀ x : ↥(principal a), localChar a x z = x.val b / (x.val a)^n := by
    intro x
    apply (eq_div_iff (pow_ne_zero n x.property)).mpr
    have k := congrArg (localChar a x) e
    rw [map_mul, map_pow, localChar_algebraMap, localChar_algebraMap] at k
    exact k
  have c : Continuous (fun x : ↥(principal a) => x.val b / (x.val a)^n) :=
    ((char_eval_cont b).comp continuous_subtypeVal).div
      (((char_eval_cont a).comp continuous_subtypeVal).pow n)
      (fun x => pow_ne_zero n x.property)
  exact c.congr fun x => (w x).symm

abbrev awayMap (a : A) : affine (Localization.Away a) ⟶ affine A :=
  Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away a)))

theorem awayMap_base (a : A) : awayMap a ≫ base A = base (Localization.Away a) := by
  exact affineMap_base (IsScalarTower.toAlgHom ℂ A (Localization.Away a))

theorem localChar_comp (a : A) (x : ↥(principal a)) :
    affineMap (localChar a x) ≫ awayMap a = affineMap x.val := by
  have e : CommRingCat.ofHom (algebraMap A (Localization.Away a)) ≫
      CommRingCat.ofHom (localChar a x).toRingHom = CommRingCat.ofHom x.val.toRingHom := by
    ext b
    exact localChar_algebraMap a x b
  rw [affineMap, awayMap, ← Spec.map_comp, e]

end AnalyticPoints
