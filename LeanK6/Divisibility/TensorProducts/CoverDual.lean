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

public import LeanK6.Divisibility.TensorProducts.CoverDualCore

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace LeanK6.TraceBounds.External
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double Module
open LeanK6.TraceBounds.Center
open scoped Kronecker Matrix
set_option maxHeartbeats 650000
set_option maxRecDepth 4500

variable {K H ι : Type} [Field K] [Fintype ι] [DecidableEq ι] {t : Table ι}
  [Ring H] [HopfAlgebra K H] {b : Basis ι K H} {hb : Fits b t}
  (hs : Function.Involutive (HopfAlgebra.antipode K (A := H)))
  {HE : Type} [Ring HE] [HopfAlgebra K HE]
  {be : Basis (ι × ι) K HE} (hbe : Fits be (times t t))
  (hse : Function.Involutive (HopfAlgebra.antipode K (A := HE)))
  {he : read be = grid (read b) (cop (read b))}

local notation "dualW" => LeanK6.Flag.TensorSlots.State.contra

namespace Cover
variable {U : Letter.{0} (times t t) (read be)} (S : @Cover K H ι _ _ _ t _ _ b (read be) hb hs he U)

def dualInc (i : S.I) :
    Matrix U.V (S.tile i).V K :=
  Matrix.of fun (u : U.V) (v : (S.tile i).V) => S.proj i v u

def dualProj (i : S.I) :
    Matrix (S.tile i).V U.V K :=
  Matrix.of fun (v : (S.tile i).V) (u : U.V) => S.inc i u v

set_option maxHeartbeats 90000 in
theorem dual_inc_mem (i : S.I) :
    dualInc hs S i ∈ Maps (((S.tile i).dual hs).out hs he) (dualW be hbe hse U) := by
  have h := contra_tran hbe hse (U:=U) (V:=S.Port i) (S.proj_mem i)
  let F : Matrix (S.tile i).V (S.tile i).V K → Matrix U.V (S.tile i).V K :=
    fun M => dualInc hs S i * M
  constructor
  · intro j
    exact (congrArg F (dual_box_R (he:=he) hs hbe hse (S.tile i) j)).trans (h.1 j)
  · intro j
    exact (congrArg F (dual_box_A (he:=he) hs hbe hse (S.tile i) j)).trans (h.2 j)

set_option maxHeartbeats 90000 in
theorem dual_proj_mem (i : S.I) :
    dualProj hs S i ∈ Maps (dualW be hbe hse U) (((S.tile i).dual hs).out hs he) := by
  have h := contra_tran hbe hse (U:=S.Port i) (V:=U) (S.inc_mem i)
  let F : Matrix (S.tile i).V (S.tile i).V K → Matrix (S.tile i).V U.V K :=
    fun M => M * dualProj hs S i
  constructor
  · intro j
    exact (h.1 j).trans (congrArg F (dual_box_R (he:=he) hs hbe hse (S.tile i) j).symm)
  · intro j
    exact (h.2 j).trans (congrArg F (dual_box_A (he:=he) hs hbe hse (S.tile i) j).symm)

theorem dual_off (i j : S.I) (h : i ≠ j) :
    dualProj hs S i * dualInc hs S j = 0 := by
  change (S.inc i)ᵀ * (S.proj j)ᵀ = 0
  rw [← Matrix.transpose_mul,S.off j i h.symm,Matrix.transpose_zero]

theorem dual_total :
    ∑ i, dualInc hs S i * dualProj hs S i = (1 : Matrix U.V U.V K) := by
  change ∑ i, (S.proj i)ᵀ * (S.inc i)ᵀ = 1
  simp only [← Matrix.transpose_mul,← Matrix.transpose_sum,S.total,Matrix.transpose_one]

set_option maxHeartbeats 200000 in
def dual : @Cover K H ι _ _ _ t _ _ b (read be) hb hs he (dualW be hbe hse U) where
  I := S.I
  fin := S.fin
  dec := S.dec
  tile i := (S.tile i).dual hs
  inc := dualInc hs S
  proj := dualProj hs S
  inc_mem := dual_inc_mem hs hbe hse S
  proj_mem := dual_proj_mem hs hbe hse S
  split i := by
    change (S.inc i)ᵀ * (S.proj i)ᵀ = 1
    rw [← Matrix.transpose_mul,S.split,Matrix.transpose_one]
  off := dual_off hs S
  total := dual_total hs S
end Cover


end LeanK6.TraceBounds.External
