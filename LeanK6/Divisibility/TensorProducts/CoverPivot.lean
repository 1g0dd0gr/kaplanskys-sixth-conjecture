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

public import LeanK6.Divisibility.TensorProducts.CoverDual

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace LeanK6.TraceBounds.External
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double Module
open LeanK6.Ultra
open scoped Kronecker Matrix
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 140000
set_option maxHeartbeats 900000

variable {p : ℕ} [Fact p.Prime] {H ι : Type} [Fintype ι] [DecidableEq ι] {t : Table ι}
  [Ring H] [HopfAlgebra (Local p) H] {b : Basis ι (Local p) H} {hb : Fits b t}
  (hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H)))
  {HE : Type} [Ring HE] [HopfAlgebra (Local p) HE]
  {be : Basis (ι × ι) (Local p) HE} (hbe : Fits be (times t t))
  (hse : Function.Involutive (HopfAlgebra.antipode (Local p) (A := HE)))
  {he : read be = grid (read b) (cop (read b))}
  {N : ℕ} (Q : Central b hb N) (hQ : Q.Ribbon hs)
  {U : Letter.{0} (times t t) (read be)} (S : Cover hb hs he U)

namespace Cover

include hQ in
theorem admits_pivot_left (i j : S.I) :
    Admits Q (S.tile i) (((S.tile j).dual hs).dual hs) 0 (S.proj j * S.inc i) := by
  by_cases h : j = i
  · subst j
    rw [S.split]
    have a := Admits.good (X := S.tile i) (Y := ((S.tile i).dual hs).dual hs)
      (hQ.pivot (S.tile i).l).1 (hQ.pivot (S.tile i).r).1
    rwa [Matrix.one_kronecker_one] at a
  · rw [S.off j i h]
    exact Admits.zero

include hQ in
theorem admits_pivot_right (i j : S.I) :
    Admits Q (((S.tile i).dual hs).dual hs) (S.tile j) 0 (S.proj j * S.inc i) := by
  by_cases h : j = i
  · subst j
    rw [S.split]
    have a := Admits.good (X := ((S.tile i).dual hs).dual hs) (Y := S.tile i)
      (hQ.pivot (S.tile i).l).2 (hQ.pivot (S.tile i).r).2
    rwa [Matrix.one_kronecker_one] at a
  · rw [S.off j i h]
    exact Admits.zero

include hQ in
theorem allows_pivot :
    S.Allows Q (dual hs hbe hse (dual hs hbe hse S)) 0 (1 : Matrix U.V U.V (Local p)) ∧
    (dual hs hbe hse (dual hs hbe hse S)).Allows Q S 0 (1 : Matrix U.V U.V (Local p)) := by
  constructor
  · intro i j
    change Admits Q (S.tile i) (((S.tile j).dual hs).dual hs) 0
      ((S.proj j)ᵀᵀ * (1 : Matrix U.V U.V (Local p)) * (S.inc i))
    rw [Matrix.transpose_transpose,Matrix.mul_one]
    exact admits_pivot_left hs Q hQ S i j
  · intro i j
    change Admits Q (((S.tile i).dual hs).dual hs) (S.tile j) 0
      (S.proj j * (1 : Matrix U.V U.V (Local p)) * (S.inc i)ᵀᵀ)
    rw [Matrix.transpose_transpose,Matrix.mul_one]
    exact admits_pivot_right hs Q hQ S i j

end Cover

end LeanK6.TraceBounds.External
