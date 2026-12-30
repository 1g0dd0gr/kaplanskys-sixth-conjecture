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

public import LeanK6.Moduli.UniversalCurve.LocalCharts.NodeReduced

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 110000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open Finset Topology Filter


namespace Windows
open Data.Moving
open Universal
variable {m : ℕ} {R B : Type} [CommRing R] [CommRing B] {T : Tree m}
variable {d : Data m R} {A : Distance m} {i j k : Fin m} {p : Data.Moving d}

namespace NodeAlgebra
open Polynomial
variable (t : R)

abbrev embed : R[X] →+* Ring t := AdjoinRoot.of (relation t)

theorem root_square :
    high t ^ 2 = embed t X * high t - embed t (C t) := by
  have h : eval₂ (embed t) (high t) (relation t) = 0 := AdjoinRoot.eval₂_root _
  change eval₂ (embed t) (high t) (X^2 - (C X * X - C (C t)) : R[X][X]) = 0 at h
  rw [eval₂_sub,eval₂_sub,eval₂_mul,eval₂_C,eval₂_X,eval₂_C,eval₂_pow,eval₂_X] at h
  exact sub_eq_zero.mp h

theorem partner : eval₂ (embed t) (low t) (relation t) = 0 := by
  change eval₂ (embed t) (low t) (X^2 - (C X * X - C (C t)) : R[X][X]) = 0
  rw [eval₂_sub,eval₂_sub,eval₂_mul,eval₂_C,eval₂_X,eval₂_C,eval₂_pow,eval₂_X]
  change (embed t X - high t)^2 - (embed t X * (embed t X - high t) - embed t (C t)) = 0
  linear_combination root_square t

def conjugate : Ring t →+* Ring t := AdjoinRoot.lift (embed t) (low t) (partner t)

theorem conjugate_of (a : R[X]) : conjugate t (embed t a) = embed t a :=
  AdjoinRoot.lift_of (partner t)

theorem conjugate_high : conjugate t (high t) = low t := AdjoinRoot.lift_root (partner t)

theorem linear (w : Ring t) : ∃ a b : R[X], w = embed t a + embed t b * high t := by
  obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective w
  induction p using Polynomial.induction_on' with
  | add a b x y =>
    obtain ⟨k,l,h⟩ := x
    obtain ⟨r,s,e⟩ := y
    refine ⟨k+r,l+s,?_⟩
    rw [map_add,h,e,map_add,map_add];ring
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,AdjoinRoot.mk_X]
    change ∃ b c, embed t a * high t ^ n = embed t b + embed t c * high t
    induction n with
    | zero => exact ⟨a,0,by simp⟩
    | succ n ih =>
      obtain ⟨b,c,h⟩ := ih
      refine ⟨-(c * C t),b + c * X,?_⟩
      rw [pow_succ,← mul_assoc,h,map_neg,map_mul,map_add,map_mul]
      linear_combination embed t c * root_square t

theorem injective [Nontrivial R] : Function.Injective (embed t) := by
  apply AdjoinRoot.of.injective_of_monic_of_degree_pos (monic t)
  have k : degree (C (X : R[X]) * X - C (C t)) < degree (X ^ 2 : R[X][X]) := by
    rw [degree_X_pow]
    exact lt_of_le_of_lt (degree_sub_le _ _)
      (max_lt (lt_of_le_of_lt (degree_C_mul_X_le _) (by norm_num))
        (lt_of_le_of_lt degree_C_le (by norm_num)))
  rw [relation,degree_sub_eq_left_of_degree_lt k,degree_X_pow]
  norm_num

end NodeAlgebra

end Windows

end LeanK6.Divisibility.RootAlgebra.Ratios
end
