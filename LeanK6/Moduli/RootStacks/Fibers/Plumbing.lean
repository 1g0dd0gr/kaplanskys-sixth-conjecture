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

public import LeanK6.Moduli.RootStacks.Fibers.Branches

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open LeanK6.PeriodMaps.Spheres
open Finset Topology Filter


variable {m r : ℕ} {T U : Tree m}
variable {R S : Type} [CommRing R] [CommRing S]
variable {i j k a b : Fin m} {u v w : R}

namespace Data

namespace Moving
variable {d : Data m R}

namespace Seam
variable (C : Seam d)

structure Chart where
  x : R
  y : R
  product : x * y = C.t
  inside : ∀ ⦃a⦄, a ∈ C.side → IsUnit (1 - C.low a * y)
  outside : ∀ ⦃b⦄, b ∉ C.side → IsUnit (1 - C.invHigh b * x)

variable {C}

namespace Chart
variable (z : C.Chart)

theorem apart_sub (a b : Fin m) :
    C.apart a b - z.x * C.invHigh b * (1 - C.low a * z.y) = 1 - C.invHigh b * z.x := by
  unfold apart
  linear_combination C.invHigh b * C.low a * z.product

theorem coprime (ha : a ∈ C.side) (b : Fin m) :
    IsCoprime (C.coeff z.x b * (1 - C.low a * z.y)) (C.diff z.y a b) := by
  by_cases hb : b ∈ C.side
  · rw [coeff,ite_eq_left hb,one_mul]
    exact ⟨(↑(z.inside ha).unit⁻¹ : R),0,by rw [zero_mul,add_zero]; exact (z.inside ha).val_inv_mul⟩
  rw [coeff,ite_eq_right hb,diff,ite_eq_right hb]
  let w := (↑(z.outside hb).unit⁻¹ : R)
  refine ⟨-w,w,?_⟩
  rw [neg_mul,add_comm,← sub_eq_add_neg,← mul_sub,z.apart_sub]
  exact (z.outside hb).val_inv_mul

theorem cross_swap (ha : a ∈ C.side) (hb : b ∉ C.side) :
    (C.diff z.y a b - C.coeff z.x b * (1 - C.low a * z.y)) * d.den b C.i a =
      d.num b C.i a * (1 - C.invHigh b * z.x) * C.diff z.y a b := by
  rw [coeff,ite_eq_right hb,diff,ite_eq_right hb,z.apart_sub,C.external ha hb]
  unfold apart
  ring

theorem outer_swap (ha : a ∉ C.side) (hb : b ∉ C.side) (g : a ≠ b) :
    (d.den a C.i b - d.num a C.i b * (1 - C.invHigh a * z.x)) * d.den b C.i a =
      d.num b C.i a * (1 - C.invHigh b * z.x) * d.den a C.i b := by
  linear_combination d.flip g C.i + z.x * Translation.opposite g (C.outside ha) (C.upper_law ha hb)

def point : Moving d where
  num a b := if a ∈ C.side then C.coeff z.x b * (1 - C.low a * z.y)
    else d.num a C.i b * (1 - C.invHigh a * z.x)
  den a b := if a ∈ C.side then C.diff z.y a b else d.den a C.i b
  coprime {a b} _ := by
    by_cases ha : a ∈ C.side
    · simp only [ite_eq_left ha]
      exact z.coprime ha b
    simp only [ite_eq_right ha]
    exact (isCoprime_mul_unit_right_left (z.outside ha) _ _).mpr (d.coprime a C.i b)
  swap {a b} g := by
    by_cases ha : a ∈ C.side
    · by_cases hb : b ∈ C.side
      · simp only [ite_eq_left ha,ite_eq_left hb,coeff,diff]
        ring
      simp only [ite_eq_left ha,ite_eq_right hb]
      exact z.cross_swap ha hb
    by_cases hb : b ∈ C.side
    · simp only [ite_eq_right ha,ite_eq_left hb]
      linear_combination z.cross_swap hb ha
    simp only [ite_eq_right ha,ite_eq_right hb]
    exact z.outer_swap ha hb g
  incidence {a b k} g l := by
    by_cases ha : a ∈ C.side
    · simp only [ite_eq_left ha]
      linear_combination (1 - C.low a*z.y) * C.branch_law z.x z.y z.product ha g l
    simp only [ite_eq_right ha]
    linear_combination (1 - C.invHigh a*z.x) * d.chain g l C.i

theorem high : z.point.AffineAt C.i C.k z.x := by
  have e : C.low C.i = 0 := (Reads.zero d _ _).read_eq
  have f : C.invHigh C.k = 1 := (Reads.one d C.ik).read_eq
  simp only [point,AffineAt,C.first,coeff,diff,apart,ite_true,ite_eq_right C.other,e,f]
  ring

theorem low : z.point.ReciprocalAt C.i C.j z.y := by
  have e : C.low C.i = 0 := (Reads.zero d _ _).read_eq
  have f : C.low C.j = 1 := (Reads.one d C.ij).read_eq
  simp only [point,ReciprocalAt,C.first,C.second,coeff,diff,ite_true,e,f]
  ring

end Chart

end Seam
end Moving

end Data

end LeanK6.Divisibility.RootAlgebra.Ratios
end
