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

public import LeanK6.ColoredSpheres.RibbonOperators.Suffix

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Moving a strand around a tensor word in either direction -/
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

variable {I : Type w} (C : I → Label k J) {n : ℕ} {d : Fin n → ℕ} (e : J ≃ₐ[k] SplitAlg k d)
  (T : Crossing k J)

local notation "U" => fun p => Label.X (wordOf C p)
local notation "A" => fun p => Label.act (wordOf C p)

open DiskBraids
theorem block_scalar_right {X : Type*} [AddCommGroup X] [Module k X] (a : J →ₐ[k] Module.End k X) :
    T.block a trivial = TensorProduct.comm k X k := by
  ext u
  induction u using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x y =>
    have h := congrArg (acts a x) T.counit_r
    simp only [map_sum,map_smul,acts_apply,map_one,one_apply_eq_self] at h
    rw [T.block_tmul, TensorProduct.comm_tmul]
    simp only [trivial_apply,← smul_eq_mul,TensorProduct.smul_tmul,← TensorProduct.tmul_sum,h]

theorem block_scalar_left {X : Type*} [AddCommGroup X] [Module k X] (a : J →ₐ[k] Module.End k X) :
    T.block trivial a = TensorProduct.comm k k X := by
  ext u
  induction u using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x y =>
    have h := congrArg (acts a y) T.counit_l
    simp only [map_sum,map_smul,acts_apply,map_one,one_apply_eq_self] at h
    rw [T.block_tmul, TensorProduct.comm_tmul]
    simp only [trivial_apply,← smul_eq_mul,← TensorProduct.smul_tmul,← TensorProduct.sum_tmul,h]

def snoc (i : I) : ∀ (p : List I), U p ⊗[k] (C i).X ≃ₗ[k] U (p++[i])
  | [] => TensorProduct.comm k k (C i).X
  | j::p => (TensorProduct.assoc k (C j).X (U p) (C i).X).trans ((snoc i p).lTensor (C j).X)

def pass (i : I) (p : List I) : U (i::p) ≃ₗ[k] U (p++[i]) :=
  (T.block (C i).act (A p)).trans (snoc C i p)

def back (i : I) (p : List I) : U (p++[i]) ≃ₗ[k] U (i::p) :=
  (snoc C i p).symm.trans (T.block (A p) (C i).act)

theorem pass_nil (i : I) : pass C T i [] = LinearEquiv.refl k (U [i]) := by
  unfold pass
  rw [show (A []) = trivial from rfl,block_scalar_right]
  ext z
  exact (TensorProduct.comm k (C i).X k).symm_apply_apply z

theorem back_nil (i : I) : back C T i [] = LinearEquiv.refl k (U [i]) := by
  unfold back
  rw [show (A []) = trivial from rfl,block_scalar_left]
  ext z
  exact (TensorProduct.comm k k (C i).X).apply_symm_apply z

set_option maxHeartbeats 2400000 in
theorem pass_cons (i j : I) (p : List I) :
    pass C T i (j::p) = (front C T i j p).trans (inside C j (pass C T i p)) := by
  apply LinearEquiv.ext
  intro z
  change snoc C i (j::p) (T.block (C i).act (pair (C j).act (A p)) z) = _
  rw [T.block_right,snoc,LinearEquiv.trans_apply]
  erw [LinearEquiv.apply_symm_apply (TensorProduct.assoc k (C j).X (U p) (C i).X)]
  rw [pass,inside,LinearEquiv.lTensor_trans]
  rfl

theorem back_cons (i j : I) (p : List I) :
    back C T i (j::p) = (inside C j (back C T i p)).trans (front C T j i p) := by
  apply LinearEquiv.ext
  intro z
  change T.block (pair (C j).act (A p)) (C i).act ((snoc C i (j::p)).symm z) = _
  erw [T.block_left,snoc,LinearEquiv.symm_trans_apply,LinearEquiv.apply_symm_apply]
  rw [back,inside,LinearEquiv.lTensor_trans]
  rfl

theorem tracks_pass (i : I) (p : List I) :
    Tracks C T (over (i::p).length 0 p.length) (pass C T i p) := by
  induction p with
  | nil => rw [pass_nil]; exact track_refl C T _ _
  | cons j p ih =>
    have h := ih.push j rfl
    rw [up_over] at h
    rw [pass_cons,List.length_cons,List.length_cons,over]
    exact (track_edge C T 0 (p:=i::j::p) rfl).cat h

theorem tracks_back (i : I) (p : List I) :
    Tracks C T (under (i::p).length 0 p.length) (back C T i p) := by
  induction p with
  | nil => rw [back_nil]; exact track_refl C T _ _
  | cons j p ih =>
    have h := ih.push j (by simp)
    rw [up_under] at h
    rw [back_cons,List.length_cons,List.length_cons,under]
    exact h.cat (track_edge C T 0 (p:=j::i::p) rfl)

end RibbonOperators
end LeanK6.ColoredSpheres.Braid
