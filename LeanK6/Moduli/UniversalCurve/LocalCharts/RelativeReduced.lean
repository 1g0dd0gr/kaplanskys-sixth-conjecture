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

public import LeanK6.Moduli.UniversalCurve.LocalCharts.QuadraticNode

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

local instance reduced_polynomial [IsReduced R] : IsReduced R[X] := by
  constructor
  rintro f ⟨n,h⟩
  rw [← leadingCoeff_eq_zero]
  apply IsNilpotent.eq_zero
  refine ⟨n,?_⟩
  by_contra z
  rw [← leadingCoeff_pow' z,h,leadingCoeff_zero] at z
  exact z rfl

def discriminant := (X : R[X]) ^ 2 - C (4 * t)

theorem monic_discriminant : (discriminant t).Monic := by
  apply monic_X_pow_sub
  exact lt_of_le_of_lt degree_C_le (by norm_num)

theorem difference (a b : R[X]) :
    ((embed t a + embed t b * high t) - conjugate t (embed t a + embed t b * high t)) ^ 2 =
    embed t (b ^ 2 * discriminant t) := by
  rw [map_add,map_mul,conjugate_of,conjugate_of,conjugate_high,discriminant,
    map_mul,map_pow,map_sub,map_pow,map_mul C,map_ofNat C,map_mul,map_ofNat]
  change ((embed t a + embed t b * high t) -
    (embed t a + embed t b * (embed t X - high t))) ^ 2 =
    (embed t b) ^ 2 * (embed t X ^ 2 - 4 * embed t (C t))
  linear_combination 4 * (embed t b) ^ 2 * root_square t

theorem reduced_over [IsReduced R] : IsReduced (Ring t) := by
  constructor
  intro y u
  nontriviality (Ring t)
  have : Nontrivial R := (algebraMap R (Ring t)).domain_nontrivial
  have k := (Commute.all _ _).isNilpotent_sub u (u.map (conjugate t))
  have d := k.pow_succ 1
  obtain ⟨a,b,rfl⟩ := linear t y
  rw [show Nat.succ 1 = 2 from rfl,difference,IsNilpotent.map_iff (injective t)] at d
  have rb : b ^ 2 = 0 :=
    mem_nonZeroDivisors_iff_right.mp (monic_discriminant t).mem_nonZeroDivisors _ d.eq_zero
  have z : b = 0 := IsNilpotent.eq_zero ⟨2,rb⟩
  rw [z,map_zero,zero_mul,add_zero,IsNilpotent.map_iff (injective t)] at u
  rw [z,u.eq_zero,map_zero,zero_mul,add_zero]

end NodeAlgebra

theorem reduced_chart [IsReduced R] (hm : 2 ≤ m) (h : d.Fits T) (q : Slot T) :
    IsReduced (Coordinate hm h q) := by
  let P := model hm h q
  have : IsReduced P.Source := by
    cases q with
    | input i => exact NodeAlgebra.reduced_polynomial (R:=R)
    | output => exact NodeAlgebra.reduced_polynomial (R:=R)
    | node N => exact NodeAlgebra.reduced_over (Seam.ofTree h N).t
  exact inferInstanceAs (IsReduced (Localization.Away P.key))

end Windows

end LeanK6.Divisibility.RootAlgebra.Ratios
end
