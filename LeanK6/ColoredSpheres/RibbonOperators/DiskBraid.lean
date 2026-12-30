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

public import LeanK6.ColoredSpheres.RibbonOperators.DiskAct
public import LeanK6.ColoredSpheres.RibbonOperators.PairTurn

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-! # Braided commutativity, trivial twist, and central invariants -/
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

open DirectSum
variable {I : Type w} [DecidableEq I] (C : I → Label k J) (T : Crossing k J)

local notation "U" => fun p => Label.X (wordOf C p)
local notation "α" => fun p => Label.act (wordOf C p)

local notation "B" => DiskAlg C T

theorem single_braid (p q : List I) (x : U p) (y : U q) :
    single C T p x * single C T q y =
      ∑ i, single C T q ((α q) (T.r i) y) * single C T p ((α p) (T.l i) x) := by
  rw [single_mul,← single_move C T (Walk.cross C T p q),cross_join,T.block_tmul]
  simp only [map_sum,single_mul]

theorem disk_braided (x y : B) :
    x * y = ∑ i, diskAct C T (T.r i) y * diskAct C T (T.l i) x := by
  induction x using disk_ind C T with
  | zero => simp
  | add x z hx hz => simp only [add_mul,map_add,mul_add,Finset.sum_add_distrib,hx,hz]
  | of p x =>
    induction y using disk_ind C T with
    | zero => simp
    | add y z hy hz => simp only [mul_add,map_add,add_mul,Finset.sum_add_distrib,hy,hz]
    | of q y =>
      rw [single_braid]
      simp only [diskAct_single]

theorem disk_twist (hs : Function.Involutive (antipode k (A:=J)))
    (hc : ∀ i, (C i).act T.curl = 1) : diskAct C T T.twist = 1 := by
  apply disk_ext C T
  intro p x
  rw [diskAct_single,← whole_rigid T C hc p x hs,single_move C T (whole_walk C T p)]
  rfl

theorem disk_curl (hs : Function.Involutive (antipode k (A:=J)))
    (hc : ∀ i, (C i).act T.curl = 1) : diskAct C T T.curl = 1 := by
  have h := congrArg (diskAct C T) (T.curl_twist hs)
  rwa [map_mul,disk_twist C T hs hc,mul_one,map_one] at h

theorem disk_identity :
    (LinearMap.mul' k (B)).comp (T.block (diskAct C T) (diskAct C T)).toLinearMap =
      LinearMap.mul' k (B) := by
  apply TensorProduct.ext'
  intro x y
  rw [LinearMap.comp_apply,LinearEquiv.coe_coe,T.block_tmul,map_sum]
  exact (disk_braided C T x y).symm

theorem disk_fullTurn :
    (LinearMap.mul' k (B)).comp (T.fullTurn (diskAct C T) (diskAct C T)).toLinearMap =
      LinearMap.mul' k (B) := by
  have h := disk_identity C T
  apply LinearMap.ext
  intro z
  rw [LinearMap.comp_apply,LinearEquiv.coe_coe,T.fullTurn_apply]
  exact (LinearMap.congr_fun h _).trans (LinearMap.congr_fun h z)

theorem disk_commutative {x : B} (hx : x ∈ invSpace (diskAct C T)) (y : B) :
    Commute x y := by
  have h := congrArg (fun g => diskAct C T g y * x) T.counit_l
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,Finset.sum_mul,
    smul_mul_assoc,map_one,one_apply_eq_self] at h
  unfold Commute SemiconjBy
  rw [disk_braided C T x y]
  simp only [hx _,mul_smul_comm]
  exact h

end RibbonOperators
end LeanK6.ColoredSpheres.Braid

