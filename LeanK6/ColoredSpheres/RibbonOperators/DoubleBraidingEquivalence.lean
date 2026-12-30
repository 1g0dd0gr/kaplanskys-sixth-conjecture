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

public import LeanK6.ColoredSpheres.RibbonOperators.Fact
public import LeanK6.Divisibility.TensorProducts.PBW

@[expose] public section

/-!
# Nondegeneracy for the Drinfeld double
-/
noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
namespace LeanK6.ColoredSpheres.Braid
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

variable {k J : Type*} [Field k] [Ring J] [HopfAlgebra k J]

namespace BuildDouble
open LeanK6.Power.Half LeanK6.GroundField LeanK6.Power.Half.Double LeanK6.TraceBounds
variable {ι H β : Type*} [Fintype ι] [DecidableEq ι] {t : Table ι} [Ring H] [HopfAlgebra k H]
  [Fintype β] [DecidableEq β]

theorem Rmatrix_bijective (b : Basis ι k H) (hb : Fits b t)
    (hs : Function.Involutive (HopfAlgebra.antipode k (A:=H)))
    (c : Basis β k (Presented t (read b))) :
    letI := DoubleOperations.hopf b hb hs c
    Function.Bijective (Rmatrix b hb hs c).drinfeld := by
  letI := DoubleOperations.hopf b hb hs c
  haveI : Module.Finite k (Presented t (read b)) := finite_presented hb
  exact @canonical_bijective k _ _ _ _ _ _ _ _ (universal t (read b)) (DoubleOperations.generates b)
    (DoubleOperations.r_model b hb hs c) (DoubleOperations.a_model b hb hs c) (finite_presented hb) (DoubleOperations.square b hb hs c)
    (span_top hb) (pbw_core b hb)

end BuildDouble

end LeanK6.ColoredSpheres.Braid
