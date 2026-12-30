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

public import LeanK6.ColoredSpheres.RibbonOperators.Pass
public import LeanK6.ColoredSpheres.RibbonOperators.TwistOrders

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # The full twist on ordinary words and its finite order -/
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
local notation "A" => fun p => Label.act (wordOf C p)

open DiskBraids

def whole : ∀ p : List I, U p ≃ₗ[k] U p
  | [] => LinearEquiv.refl k (U [])
  | i::p => (inside C i (whole p)).trans (T.fullTurn (C i).act (A p))

theorem pass_back (i : I) (p : List I) :
    (pass C T i p).trans (back C T i p) = T.fullTurn (C i).act (A p) := by
  ext z; simp only [pass,back,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]; rfl

theorem tracks_whole (p : List I) :
    Tracks C T (twist p.length 0 p.length) (whole C T p) := by
  induction p with
  | nil => exact track_refl C T _ _
  | cons i p ih =>
    have h := (tracks_pass C T i p).cat (tracks_back C T i p)
    rw [pass_back] at h
    have t := ih.push i rfl
    rw [up_twist] at t
    rw [List.length_cons,twist]
    exact t.cat h

theorem whole_walk (p : List I) : Walk C T (whole C T p) :=
  (tracks_whole C T p).walk rfl

theorem inside_pow (i : I) {p : List I} (f : U p ≃ₗ[k] U p) (b : ℕ) :
    inside C i (f^b) = (inside C i f)^b := by
  induction b with
  | zero => rw [pow_zero,pow_zero]; exact inside_refl C _ _
  | succ b ih =>
    rw [pow_succ,pow_succ]
    exact (inside_cat C i f (f^b)).trans (congrArg (fun u => (inside C i f).trans u) ih)

theorem mapJoin_pow {p q : List I} (f : U p ≃ₗ[k] U p) (g : U q ≃ₗ[k] U q) (b : ℕ) :
    mapJoin C (f^b) (g^b) = (mapJoin C f g)^b := by
  induction b with
  | zero => rw [pow_zero,pow_zero,pow_zero]; exact mapJoin_refl C _ _
  | succ b ih =>
    rw [pow_succ,pow_succ,pow_succ]
    exact (mapJoin_cat C f g (f^b) (g^b)).trans (congrArg (fun u => (mapJoin C f g).trans u) ih)

theorem whole_pow (hs : Function.Involutive S) {b : ℕ} (h : T.curl ^ b = 1) (p : List I) :
    (whole C T p)^b = 1 := by
  induction p with
  | nil => exact one_pow b
  | cons i p ih =>
    let f := whole C T p
    have hf := (whole_walk C T p).equiv
    have ht : Commute (T.fullTurn (C i).act (A p)) (inside C i f) := by
      apply LinearEquiv.ext
      intro z
      have hr := (show Equivariant (C i).act (C i).act (LinearMap.id : Module.End k (C i).X)
          from fun _ _ => rfl)
      change T.block (A p) (C i).act (T.block (C i).act (A p)
        (TensorProduct.map LinearMap.id f.toLinearMap z)) = _
      rw [T.natural _ _ _ _ _ _ hr hf,T.natural _ _ _ _ _ _ hf hr]
      rfl
    refine (ht.mul_pow b).trans ?_
    erw [T.fullTurn_pow _ _ hs h,one_mul,← inside_pow C i f b]
    change inside C i ((whole C T p)^b) = _
    rw [ih]; exact inside_refl C i p

end RibbonOperators
end LeanK6.ColoredSpheres.Braid
