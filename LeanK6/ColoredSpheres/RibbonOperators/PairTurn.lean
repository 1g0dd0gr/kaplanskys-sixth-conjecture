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

public import LeanK6.ColoredSpheres.RibbonOperators.PairPad
public import LeanK6.ColoredSpheres.RibbonOperators.FuseTurn

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-! # A normalized cluster braid is exactly its full turn on tensor blocks -/
noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
namespace LeanK6.ColoredSpheres.Braid
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

namespace RibbonOperators
open LeanK6.GroundField LeanK6.PeriodMaps.InvariantIntegral
universe u v w
variable {k : Type u} {J : Type v} [Field k] [Ring J] [HopfAlgebra k J]

local notation "S" => antipode k (A:=J)
variable {I : Type w} (C : I → Label k J) {n : ℕ} {d : Fin n → ℕ} (e : J ≃ₐ[k] SplitAlg k d)
  (T : Crossing k J)

local notation "U" => fun p => Label.X (wordOf C p)


open DiskBraids

variable (hs : Function.Involutive (antipode k (A:=J))) (hC : ∀ i, (C i).act T.curl = 1)

include hs hC in
theorem whole_rigid_inv (s : List I) (x : U s) :
    (whole C T s).symm x = (wordOf C s).act T.curl x := by
  apply (whole C T s).injective
  rw [LinearEquiv.apply_symm_apply,whole_rigid T C hC s _ hs,
    ← mul_apply_eq_comp,← map_mul,T.twist_curl hs,map_one,one_apply_eq_self]

include hs hC in
theorem cross_turn (p q : List I) (u : U p ⊗[k] U q) :
    doubleCross C T p q (joinOf C p q u) = joinOf C p q (T.fullTurn (wordOf C p).act (wordOf C q).act u) := by
  induction u using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x y =>
    rw [doubleCross,LinearEquiv.trans_apply,mapJoin_tmul,whole_rigid_inv C T hs hC,
      whole_rigid_inv C T hs hC,whole_rigid T C hC _ _ hs,T.fullTurn_twist _ _ hs,
      TensorProduct.map_tmul]
    exact (join_equiv C p q T.twist _).symm

end RibbonOperators
end LeanK6.ColoredSpheres.Braid

