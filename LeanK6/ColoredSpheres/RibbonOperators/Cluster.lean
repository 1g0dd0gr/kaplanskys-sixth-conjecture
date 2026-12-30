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

public import LeanK6.ColoredSpheres.RibbonOperators.Group
public import LeanK6.ColoredSpheres.RibbonOperators.PairTurn
public import LeanK6.ColoredSpheres.RelativeHomology.Block

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Normalized pair twists on grouped fourfold tensors -/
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



section
variable {C T} {p q : List I} {m : ℕ} {f : (wordOf C p).X ≃ₗ[k] (wordOf C p).X}

theorem Tracks.relabel {g : DiskBraids.Disk m} (hf : Tracks C T g f) (h : p=q) :
    Tracks C T g ((changeOf C h).symm.trans (f.trans (changeOf C h))) := by
  subst q
  intro z
  exact hf z

theorem Tracks.resize (B : ∀ m, DiskBraids.Disk m) (hf : Tracks C T (B p.length) f)
    (h : p.length=m) : Tracks C T (B m) f := by
  subst m
  exact hf

end
variable (p q r s : List I)

def first3 : U (p++(q++r)) ≃ₗ[k] U (p++(q++r)) :=
  let h := changeOf C (List.append_assoc p q r)
  h.symm.trans ((mapJoin C (doubleCross C T p q) (LinearEquiv.refl k (U r))).trans h)

theorem first3_tracks :
    Tracks C T (barePair (p++(q++r)).length 0 p.length q.length) (first3 C T p q r) := by
  have h := (tracks_pair C T p q).postPair r (by simp)
  have t := Tracks.resize (fun m => barePair m 0 p.length q.length) h
    (congrArg List.length (List.append_assoc p q r))
  exact t.relabel (List.append_assoc p q r)

variable (hs : Function.Involutive (antipode k (A:=J))) (hC : ∀ i, (C i).act T.curl = 1)

include hs hC in
theorem first3_action (z : U p ⊗[k] (U q ⊗[k] U r)) :
    first3 C T p q r (group3 C p q r z) =
      group3 C p q r (LeanK6.PeriodMaps.Unpack.exchange T
        (wordOf C p).act (wordOf C q).act (U r) z) := by
  induction z using TensorProduct.inductionOn with

  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x v =>
    induction v using TensorProduct.inductionOn with

    | add y z hy hz => simp only [TensorProduct.tmul_add,map_add,hy,hz]
    | tmul y z =>
      rw [LeanK6.PeriodMaps.Unpack.exchange_apply,group3_assoc,group3_apply,← join_assoc]
      rw [first3,LinearEquiv.trans_apply,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,
        mapJoin_tmul,cross_turn C T hs hC,LinearEquiv.refl_apply]

def twoCuts (side : Bool) : U (p++(q++(r++s))) ≃ₗ[k] U (p++(q++(r++s))) :=
  if side then first3 C T p q (r++s)
  else mapJoin C (LinearEquiv.refl k (U p)) (first3 C T q r s)

theorem twoCuts_tracks (side : Bool) : Tracks C T
    (if side then barePair (p++(q++(r++s))).length 0 p.length q.length
    else barePair (p++(q++(r++s))).length p.length q.length r.length)
    (twoCuts C T p q r s side) := by
  cases side with
  | true => exact first3_tracks C T p q (r++s)
  | false => exact (first3_tracks C T q r s).prePair p

include hs hC in
theorem twoCuts_action (side : Bool) (z : U p ⊗[k] (U q ⊗[k] (U r ⊗[k] U s))) :
    twoCuts C T p q r s side (group4 C p q r s z) = group4 C p q r s
      (LeanK6.PeriodMaps.Unpack.sourceTurn T (wordOf C p).act
        (wordOf C q).act (wordOf C r).act side z) := by
  induction z using TensorProduct.inductionOn with

  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x v =>
    cases side with
    | false =>
      change mapJoin C (LinearEquiv.refl k (U p)) (first3 C T q r s)
        (group4 C p q r s (x ⊗ₜ[k] v)) = group4 C p q r s
          ((LeanK6.PeriodMaps.Unpack.exchange T (wordOf C q).act (wordOf C r).act (U s)).lTensor
          (U p) (x ⊗ₜ[k] v))
      rw [LinearMap.lTensor_tmul,group4_eq,group4_eq,mapJoin_tmul,LinearEquiv.refl_apply,
        first3_action _ _ _ _ _ hs hC]
    | true =>
      change first3 C T p q (r++s) (group4 C p q r s (x ⊗ₜ[k] v)) =
        group4 C p q r s (LeanK6.PeriodMaps.Unpack.exchange T
          (wordOf C p).act (wordOf C q).act _ (x ⊗ₜ[k] v))
      induction v using TensorProduct.inductionOn with

      | add y z hy hz => simp only [TensorProduct.tmul_add,map_add,hy,hz]
      | tmul y z =>
        rw [LeanK6.PeriodMaps.Unpack.exchange_apply,group4_assoc,group4_pre,
          first3_action _ _ _ _ _ hs hC,LeanK6.PeriodMaps.Unpack.exchange_apply]

end RibbonOperators
end LeanK6.ColoredSpheres.Braid

