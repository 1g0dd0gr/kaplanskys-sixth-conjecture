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

public import LeanK6.ColoredSpheres.RibbonOperators.Assemble
public import LeanK6.ColoredSpheres.RibbonOperators.WordPivot

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Diagonal labels are twist-trivial, and word twists are whole turns -/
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
variable {n : ℕ} {d : Fin n → ℕ} (e : J ≃ₐ[k] SplitAlg k d)
  (T : Crossing k J)

local notation "V" => fun p => Label.X (word e p)
local notation "U" => fun p => Label.X (doubleWord e p)

variable {p q r : List (Fin n)}

theorem diagonal_curl (hs : Function.Involutive (antipode k (A:=J))) (i : Fin n) :
    (diagonal e i).act (T.doubled hs).curl = 1 := by
  apply LinearMap.ext
  intro F
  change Module.End k (Fin (d i) → k) at F
  change endAction (simple e i) (T.doubled hs).curl F = F
  rw [Crossing.doubled,Crossing.product_curl,endAction_apply,T.antipode_reverse_curl hs]
  have ht : Commute (simple e i T.curl) F := by
    obtain ⟨t,ht⟩ := T.simple_scalar e i hs
    rw [ht]
    exact (Commute.one_left F).smul_left t
  rw [← Crossing.twist,ht.eq,mul_assoc,← map_mul,T.curl_twist hs,map_one,mul_one]

theorem whole_rigid {I : Type w} (C : I → Label k J)
    (h : ∀ i, (C i).act T.curl = 1) (s : List I) (x : (wordOf C s).X)
    (hS : Function.Involutive S) :
    whole C T s x = (wordOf C s).act T.twist x := by
  induction s with
  | nil =>
    change k at x
    change x = trivial (k:=k) T.twist x
    rw [trivial_apply,twist_counit T hS,one_mul]
  | cons i s ih =>
    change (C i).X ⊗[k] (wordOf C s).X at x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul x y =>
      rw [whole_step C T hS,h,ih,← mul_apply_eq_comp,← map_mul,T.curl_twist hS,
        map_one,one_apply_eq_self,one_apply_eq_self]

theorem double_whole (hs : Function.Involutive (antipode k (A:=J))) (s : List (Fin n)) (x : U s) :
    whole (diagonal e) (T.doubled hs) s x = (doubleWord e s).act (T.doubled hs).twist x :=
  whole_rigid _ _ (diagonal_curl e T hs) s x (Crossing.prod_involutive hs)

theorem double_whole_inv (hs : Function.Involutive (antipode k (A:=J))) (s : List (Fin n)) (x : U s) :
    (whole (diagonal e) (T.doubled hs) s).symm x =
      (doubleWord e s).act (T.doubled hs).curl x := by
  apply (whole (diagonal e) (T.doubled hs) s).injective
  rw [LinearEquiv.apply_symm_apply,double_whole,← mul_apply_eq_comp,← map_mul,
    Crossing.twist_curl _ (Crossing.prod_involutive hs),map_one,one_apply_eq_self]

end RibbonOperators
end LeanK6.ColoredSpheres.Braid

