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

public import LeanK6.InvariantTensors.FusionRules.Bend
public import LeanK6.InvariantTensors.FusionRules.Triple
public import LeanK6.InvariantTensors.FusionRules.Expand

/-! # The two weighted insertions after taking the last partial trace -/
@[expose] public section
noncomputable section
namespace LeanK6.Fusion.Trivalent
open LeanK6.Rigidity Matrix
open scoped Kronecker

variable {S k : Type} [Fintype S] [DecidableEq S] {F : Rules S} {V : S → Type}
    [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)] [Field k] (T : Trivalent F V k)

def nested (a b c f : S) (Y : Matrix (V a × V f) (V a × V f) k) :=
  ∑ l, Fusion.insert (T.u b c f l) (T.p b c f l) Y

def operation (X : Blocks F.n k) (a b c : S) :=
  (1 : Matrix (V a) (V a) k) ⊗ₖ T.expand X b c +
    ∑ f, T.nested a b c f (T.expand X a f)

theorem exchange {L C Q R : Type} [Fintype L] [Fintype C] [Fintype Q] [Fintype R]
    (x : L → C → Q → R → k) :
    (∑ l, ∑ t, ∑ q, ∑ r, x l t q r) = ∑ q, ∑ r, ∑ l, ∑ t, x l t q r := by
  have h := Finset.sum_comm (s := (Finset.univ : Finset (L × C)))
    (t := (Finset.univ : Finset (Q × R))) (f := fun a b => x a.1 a.2 b.1 b.2)
  simpa only [Fintype.sum_prod_type] using h

theorem weighted_exchange {Q R : Type} [Fintype Q] [Fintype R]
    (z : S → k) (x : S → Q → R → k) :
    (∑ c, z c * (∑ q, ∑ r, x c q r)) = ∑ q, ∑ c, ∑ r, z c * x c q r := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]

theorem nested_entry (a b c f : S) (Y : Matrix (V a × V f) (V a × V f) k)
    (i j : V a) (v w : V b) :
    third (T.nested a b c f Y) (i,v) (j,w) =
      ∑ q, ∑ r, (∑ l, ∑ t, T.u b c f l (v,t) r * T.p b c f l q (w,t)) * Y (i,r) (j,q) := by
  rw [nested,third_sum]
  simp only [Matrix.sum_apply,third_apply,insert_apply,Finset.sum_mul]
  exact exchange (fun l t q r => T.u b c f l (v,t) r * T.p b c f l q (w,t) * Y (i,r) (j,q))

variable [CharZero k]

theorem nested_sum (a b f : S) (Y : Matrix (V a × V f) (V a × V f) k) :
    (∑ c, (F.d c : k) • third (T.nested a b c f Y)) =
      (F.d f : k) • (second Y ⊗ₖ (1 : Matrix (V b) (V b) k)) := by
  ext ⟨i,v⟩ ⟨j,w⟩
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,nested_entry]
  rw [weighted_exchange]
  have he (q : V f) :
      (∑ c, ∑ r, (F.d c : k) *
        ((∑ l, ∑ t, T.u b c f l (v,t) r * T.p b c f l q (w,t)) * Y (i,r) (j,q))) =
      (F.d f : k) * (Y (i,q) (j,q) * (1 : Matrix (V b) (V b) k) v w) := by
    rw [Finset.sum_comm]
    have haux (r : V f) : (∑ c, (F.d c : k) *
        ((∑ l, ∑ t, T.u b c f l (v,t) r * T.p b c f l q (w,t)) * Y (i,r) (j,q))) =
        ((F.d f : k) * ((1 : Matrix (V b) (V b) k) v w *
          (1 : Matrix (V f) (V f) k) r q)) * Y (i,r) (j,q) := by
      simp only [← mul_assoc,← Finset.sum_mul,T.regular]
    simp only [haux]
    rw [Finset.sum_eq_single q]
    · rw [Matrix.one_apply_eq,mul_one,mul_assoc,mul_comm _ (Y (i,q) (j,q))]
    · intro r _ hr
      rw [Matrix.one_apply_ne hr,mul_zero,mul_zero,zero_mul]
    · simp
  simp only [he]
  simp only [second,of_apply,Matrix.kronecker_apply,Finset.sum_mul,Finset.mul_sum]

theorem average_operation (X : Blocks F.n k) (a b : S) :
    (∑ c, (F.d c : k) • third (T.operation X a b c)) =
      (F.avg X a / F.d a + F.avg X b / F.d b) •
        (1 : Matrix (V a × V b) (V a × V b) k) := by
  simp only [operation,third_add,third_sum,third_kronecker,smul_add,Finset.smul_sum,
    Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun c f => (F.d c : k) • third (T.nested a b c f (T.expand X a f)))]
  have h1 : (∑ c, (F.d c : k) • ((1 : Matrix (V a) (V a) k) ⊗ₖ
      second (T.expand X b c))) = (F.avg X b / F.d b) •
        (1 : Matrix (V a × V b) (V a × V b) k) := by
    simp only [← kronecker_smul,← kronecker_sum_right,T.average_second]
    rw [kronecker_smul,one_kronecker_one]
  have h2 : (∑ f, (F.d f : k) • (second (T.expand X a f) ⊗ₖ
      (1 : Matrix (V b) (V b) k))) = (F.avg X a / F.d a) •
        (1 : Matrix (V a × V b) (V a × V b) k) := by
    simp only [← smul_kronecker,← kronecker_sum_left,T.average_second]
    rw [smul_kronecker,one_kronecker_one]
  simp only [T.nested_sum,h1,h2,add_smul]
  rw [add_comm]

end LeanK6.Fusion.Trivalent
