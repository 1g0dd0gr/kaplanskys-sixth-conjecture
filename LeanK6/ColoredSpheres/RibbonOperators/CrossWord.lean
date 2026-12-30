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

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Geometric crossing of concatenated words agrees with the ordinary R-action -/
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
theorem walk_change {p q : List I} (h : p = q) : Walk C T (changeOf C h) := by
  subst q; exact .refl _

theorem join_right (p : List I) (x : U p) (a : k) :
    changeOf C (List.append_nil p) (joinOf C p [] (x ⊗ₜ[k] a)) = a • x := by
  induction p with
  | nil => change k at x; exact mul_comm x a
  | cons i p ih =>
    change (C i).X ⊗[k] U p at x
    induction x using TensorProduct.inductionOn with
    | add x z hx hz => simp only [TensorProduct.add_tmul,map_add,hx,hz,smul_add]
    | tmul x z =>
      change changeOf C (congrArg (i :: ·) (List.append_nil p))
        (x ⊗ₜ[k] joinOf C p [] (z ⊗ₜ[k] a)) = _
      rw [change_cons C i (List.append_nil p),ih,TensorProduct.tmul_smul]

theorem snoc_eq (i : I) (p : List I) (x : U p) (y : (C i).X) :
    snoc C i p (x ⊗ₜ[k] y) = joinOf C p [i] (x ⊗ₜ[k] (y ⊗ₜ[k] (1:k))) := by
  induction p with
  | nil =>
    change k at x
    change y ⊗ₜ[k] x = x • (y ⊗ₜ[k] (1:k))
    rw [← TensorProduct.tmul_smul,smul_eq_mul,mul_one]
  | cons j p ih =>
    change (C j).X ⊗[k] U p at x
    induction x using TensorProduct.inductionOn with
    | add x z hx hz => simp only [TensorProduct.add_tmul,map_add,hx,hz]
    | tmul x z =>
      change x ⊗ₜ[k] snoc C i p (z ⊗ₜ[k] y) = x ⊗ₜ[k] joinOf C p [i] (z ⊗ₜ[k] (y ⊗ₜ[k] (1:k)))
      rw [ih]

def crossOf (p q : List I) : U (p++q) ≃ₗ[k] U (q++p) :=
  ((joinOf C p q).symm.trans (T.block (A p) (A q))).trans (joinOf C q p)

theorem cross_join (p q : List I) (z : U p ⊗[k] U q) :
    crossOf C T p q (joinOf C p q z) = joinOf C q p (T.block (A p) (A q) z) := by
  rw [crossOf,LinearEquiv.trans_apply,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]

theorem cross_nil (q : List I) :
    crossOf C T [] q = (changeOf C (List.append_nil q)).symm := by
  apply join_eq C (p:=[]) (r:=q)
  intro x y
  change k at x
  apply (changeOf C (List.append_nil q)).injective
  erw [LinearEquiv.apply_symm_apply (changeOf C (List.append_nil q)),cross_join C T [] q]
  change changeOf C (List.append_nil q) (joinOf C q [] (T.block trivial (A q) (x ⊗ₜ[k] y))) = _
  rw [block_scalar_left,TensorProduct.comm_tmul,join_right]
  rfl

def passJoin (i : I) (p q : List I) : U (i::(q++p)) ≃ₗ[k] U (q++(i::p)) :=
  (mapJoin C (pass C T i q) (LinearEquiv.refl k (U p))).trans
    (changeOf C (List.append_assoc q [i] p))

theorem pass_apply (i : I) (q : List I) (x : (C i).X) (y : U q) :
    pass C T i q (x ⊗ₜ[k] y) =
    ∑ l, joinOf C q [i] ((A q) (T.r l) y ⊗ₜ[k] ((C i).act (T.l l) x ⊗ₜ[k] (1:k))) := by
  change snoc C i q (T.block (C i).act (A q) (x ⊗ₜ[k] y)) = _
  rw [T.block_tmul,map_sum]
  exact Finset.sum_congr rfl fun _ _ => snoc_eq C i q _ _

theorem pass_join (i : I) (p q : List I) (x : (C i).X) (y : U q) (z : U p) :
    passJoin C T i p q (x ⊗ₜ[k] joinOf C q p (y ⊗ₜ[k] z)) =
      ∑ l, joinOf C q (i::p) ((A q) (T.r l) y ⊗ₜ[k] ((C i).act (T.l l) x ⊗ₜ[k] z)) := by
  rw [passJoin,LinearEquiv.trans_apply,← join_cons C i q p x y z]
  erw [mapJoin_tmul C (pass C T i q) (LinearEquiv.refl k (U p)) (x ⊗ₜ[k] y) z]
  erw [pass_apply C T i q x y]
  simp only [map_sum,
    LinearEquiv.refl_apply,TensorProduct.sum_tmul]
  apply Finset.sum_congr rfl
  intro l _
  erw [join_assoc C q [i] p]
  change joinOf C q (i::p) ((A q) (T.r l) y ⊗ₜ[k] ((C i).act (T.l l) x ⊗ₜ[k] ((1:k) • z))) = _
  rw [one_smul]

theorem cross_cons (i : I) (p q : List I) :
    crossOf C T (i::p) q =
      (inside C i (crossOf C T p q)).trans (passJoin C T i p q) := by
  apply join_eq C (p:=i::p) (r:=q)
  intro x y
  change (C i).X ⊗[k] U p at x
  induction x using TensorProduct.inductionOn with
  | add x z hx hz => simp only [TensorProduct.add_tmul,map_add,hx,hz]
  | tmul x z =>
    rw [LinearEquiv.trans_apply,cross_join,join_cons]
    erw [inside_apply C i (crossOf C T p q) x (joinOf C p q (z ⊗ₜ[k] y)),cross_join]
    change joinOf C q (i::p) (T.block (pair (C i).act (A p)) (A q) ((x ⊗ₜ[k] z) ⊗ₜ[k] y)) = _
    rw [T.block_pair_left,Finset.sum_comm,T.block_tmul]
    simp only [map_sum,TensorProduct.tmul_sum,pass_join]

theorem Walk.cross (p q : List I) : Walk C T (crossOf C T p q) := by
  induction p with
  | nil => rw [cross_nil]; exact (walk_change C T _).inv
  | cons i p ih =>
    rw [cross_cons]
    have h := ((tracks_pass C T i q).walk rfl).suffix p
    exact (.cat (.push i ih) (.cat h (walk_change C T _)))

abbrev cross (p q : List (Fin n)) := crossOf (letter e) T p q

theorem Moves.cross (p q : List (Fin n)) : Moves e T (RibbonOperators.cross e T p q) :=
  Walk.cross (letter e) T p q

end RibbonOperators
end LeanK6.ColoredSpheres.Braid

