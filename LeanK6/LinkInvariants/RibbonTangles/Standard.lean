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

public import LeanK6.LinkInvariants.RibbonTangles.Letters
public import LeanK6.ColoredSpheres.RibbonOperators.Matrix

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # The standard realization of the presented double over an arbitrary field -/

noncomputable section
namespace LeanK6.Ribbon
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double
open LeanK6.ColoredSpheres.Braid Module

set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 5200

section Double

variable {K H ι α : Type} [Field K] [Ring H] [HopfAlgebra K H]
    [Fintype ι] [DecidableEq ι] {t : Table ι}
    (b : Basis ι K H) (hb : Fits b t)
    (hs : Function.Involutive (HopfAlgebra.antipode K (A := H)))
    [Fintype α] [DecidableEq α] (c : Basis α K (Presented t (read b)))

def standard :
    letI := DoubleOperations.hopf b hb hs c
    Realization t (read b) (Presented t (read b)) := by
  letI := DoubleOperations.hopf b hb hs c
  exact ⟨AlgEquiv.refl, BuildDouble.Rmatrix b hb hs c, DoubleOperations.square b hb hs c,
    DoubleOperations.r_model b hb hs c, DoubleOperations.a_model b hb hs c, BuildDouble.Rmatrix_raw b hb hs c⟩

end Double
end LeanK6.Ribbon
