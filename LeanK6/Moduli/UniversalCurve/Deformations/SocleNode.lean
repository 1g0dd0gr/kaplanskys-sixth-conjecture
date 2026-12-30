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

public import LeanK6.Moduli.UniversalCurve.Deformations.SocleAxisOpen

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


namespace Models.Socle

open Polynomial Windows.NodeAlgebra

variable {R L : Type} [CommRing R] [CommRing L] [IsLocalRing L]

private theorem exchange {a b x y : L} (hx : ¬ IsUnit x) (hy : ¬ IsUnit y)
    (h : IsUnit (a + b*x)) : IsUnit (a + b*y) := by
  have ha := (IsLocalRing.isUnit_or_isUnit_of_isUnit_add h).resolve_right
    (fun z => hx (IsUnit.mul_iff.mp z).2)
  have k : IsUnit ((a + b*y) + -(b*y)) := by simpa using ha
  exact (IsLocalRing.isUnit_or_isUnit_of_isUnit_add k).resolve_right
    (fun z => hy (IsUnit.mul_iff.mp (show IsUnit (b*y) by simpa using z.neg)).2)

variable (t : R) {φ : Windows.NodeAlgebra.Ring t →+* L}

theorem norm (hx : ¬ IsUnit (φ (high t))) (hy : ¬ IsUnit (φ (low t)))
    (s : Windows.NodeAlgebra.Ring t) (u : IsUnit (φ s)) :
    ∃ p : R[X], IsUnit (φ (embed t p)) ∧ s ∣ embed t p := by
  obtain ⟨a,b,rfl⟩ := linear t s
  have l : IsUnit (φ (embed t a + embed t b * low t)) := by
    rw [map_add,map_mul] at u ⊢
    exact exchange hx hy u
  let p := a^2 + a*b*X + b^2 * Polynomial.C t
  have e : embed t p =
      (embed t a + embed t b * high t) * (embed t a + embed t b * low t) := by
    have eq : embed t X = high t + low t := (add_sub_cancel _ _).symm
    have k : embed t (Polynomial.C t) = high t * low t := (product t).symm
    unfold p
    rw [map_add,map_add,map_pow,map_mul,map_mul,map_mul,map_pow,eq,k]
    ring
  exact ⟨p,by rw [e,map_mul]; exact u.mul l,_,e⟩

theorem node (h : Fractions φ)
    (locality : ∀ r : R, IsUnit (φ (algebraMap R _ r)) → IsUnit r)
    (w : Supported (φ.comp (algebraMap R _))) : Common R := by
  by_cases hx : IsUnit (φ (high t))
  · exact on_axis h locality w _ hx (high_injective t) clear_high
  by_cases hy : IsUnit (φ (low t))
  · exact on_axis h locality w _ hy (low_injective t) clear_low
  let := (monic t).free_adjoinRoot
  exact free_over_line h (norm t hx hy) locality w

end Models.Socle

end LeanK6.Divisibility.RootAlgebra.Ratios
end
