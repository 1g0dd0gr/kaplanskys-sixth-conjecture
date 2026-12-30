/-
Copyright (c) 2026 1goddogr. All rights reserved.
Released under the Apache License, Version 2.0.
SPDX-License-Identifier: Apache-2.0
Authors: 1goddogr

Source: 1goddogr, "Kaplansky's sixth conjecture",
Hexagon 2612.01429v1 (December 12, 2026).
https://hexagonmath.org/2612.01429v1
-/
/-
Pure relative words and change of both end factors, without a freeness hypothesis.
-/
module

public import LeanK6.ColoredSpheres.InvariantHomology.Place

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 5100
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

namespace Divisibility.InvariantHomology.Outside
open Module LinearMap TensorProduct
open LeanK6.ColoredSpheres LeanK6.ColoredSpheres.Bar
open scoped LeanK6.ColoredSpheres.Bar
universe u v

attribute [local instance low] envModule wordModule
variable (k : Type u) {D A : Type v} [Field k] [CommRing D] [Algebra k D]
  [Ring A] [Algebra k A] [Algebra D A] [IsScalarTower k D A]
local notation "T" => A ⊗[k] Aᵐᵒᵖ
local notation "C" => D ⊗[k] D
local notation "P" => RelWord k D D
local notation "Q" => RelWord k D A

def segment : ∀ n, (Fin n → D) → A → (tail k D A n).V
  | 0, _, b => b
  | n+1, w, b => w 0 ⊗ₜ[k] segment n (Fin.tail w) b

theorem segment_induction (n : ℕ) {M : (tail k D A n).V → Prop}
    (pure : ∀ w : Fin n → D, ∀ b, M (segment k n w b))
    (add : ∀ x y, M x → M y → M (x+y)) (z : (tail k D A n).V) : M z := by
  induction n with
  | zero => exact pure (fun _ => 0) z
  | succ n ih =>
    change D ⊗[k] (tail k D A n).V at z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => exact add x y hx hy
    | tmul r z =>
      refine ih (M:=fun x => M (r ⊗ₜ[k] x)) (fun w b => ?_) (fun x y hx hy => ?_) z
      · simpa only [segment,Fin.cons_zero,Fin.tail_cons] using pure (Fin.cons r w) b
      · rw [TensorProduct.tmul_add]
        exact add _ _ hx hy

def row : ∀ n, (Fin (n-1) → D) → A → A → Q n
  | 0, _, a, b => a ⊗ₜ[D] b
  | n+1, w, a, b => a ⊗ₜ[k] segment k n w b

theorem row_induction (n : ℕ) {M : Q n → Prop}
    (pure : ∀ w : Fin (n-1) → D, ∀ a b, M (row k n w a b))
    (add : ∀ x y, M x → M y → M (x+y)) (z : Q n) : M z := by
  cases n with
  | zero =>
    change A ⊗[D] A at z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => exact add x y hx hy
    | tmul a b => exact pure (fun _ => 0) a b
  | succ n =>
    change A ⊗[k] (tail k D A n).V at z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => exact add x y hx hy
    | tmul a x =>
      refine segment_induction k n (M:=fun z => M (a ⊗ₜ[k] z)) (fun w b => pure w a b)
        (fun x y hx hy => ?_) x
      rw [TensorProduct.tmul_add]
      exact add _ _ hx hy

variable {B : Type v} [Ring B] [Algebra k B] [Algebra D B] [IsScalarTower k D B]

theorem last_segment (g : A →ₗ[D] B) (n : ℕ) (w : Fin n → D) (b : A) :
    lastSlot k g n (segment k n w b) = segment k n w (g b) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [segment,segment,last_tmul,ih]

theorem ends_row (f g : A →ₗ[D] B) (n : ℕ) (w : Fin (n-1) → D) (a b : A) :
    endsK k f g n (row k n w a b) = row k n w (f a) (g b) := by
  cases n with
  | zero => exact ends_zero k f g a b
  | succ n => rw [row,row,ends_tmul,last_segment]

theorem action_row (n : ℕ) (w : Fin (n-1) → D) (a b x y : A) :
    (a ⊗ₜ[k] MulOpposite.op b) • row k n w x y = row k n w (a*x) (y*b) := by
  change (a ⊗ₜ[k] MulOpposite.op b) • (show (rel k D A n).V from row k n w x y) = _
  conv_lhs => rw [← ends_id k D A n (row k n w x y)]
  rw [ends_action,ends_row]
  rfl

theorem central_row (n : ℕ) (w : Fin (n-1) → D) (r s : D) :
    (r ⊗ₜ[k] s) • row k n w (1:D) 1 = row k n w r s := by
  change outside k D D (r ⊗ₜ[k] s) • row k n w (1:D) 1 = _
  rw [outside,Algebra.TensorProduct.map_tmul]
  change (r ⊗ₜ[k] MulOpposite.op s) • row k n w (1:D) 1 = _
  rw [action_row,mul_one,one_mul]

theorem extend_row (n : ℕ) (w : Fin (n-1) → D) (a b : A) (r s : D) :
    extendBar k D A n ((a ⊗ₜ[k] MulOpposite.op b) ⊗ₜ[C] row k n w r s) =
      row k n w (r • a) (s • b) := by
  rw [extendBar_tmul]
  have p : place k D A n (row k n w r s) =
      row k n w (algebraMap D A r) (algebraMap D A s) :=
    ends_row k (Algebra.linearMap D A) (Algebra.linearMap D A) n w r s
  rw [p,action_row,← Algebra.commutes,← Algebra.smul_def,← Algebra.smul_def]

end Divisibility.InvariantHomology.Outside
