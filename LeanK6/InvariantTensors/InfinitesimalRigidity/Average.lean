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

public import LeanK6.InvariantTensors.InfinitesimalRigidity.Layer
public import LeanK6.InvariantTensors.InfinitesimalRigidity.Classes
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp

/-! # Averaging the associator cocycle on a trivalent basis -/
@[expose] public section
noncomputable section
namespace LeanK6.Rigidity.Rules
open Matrix
open scoped Kronecker

variable {S k : Type*} [Fintype S] [Field k] (F : Rules S)

abbrev Left (a b c d : S) := Branch F.n (fun e => (a,b,e)) (fun e => (e,c,d))
abbrev Right (a b c d : S) := Branch F.n (fun f => (b,c,f)) (fun f => (a,f,d))

structure Associator (k : Type*) where
  m : ∀ a b c d, Matrix (F.Right a b c d) (F.Left a b c d) k
  inv : ∀ a b c d, Matrix (F.Left a b c d) (F.Right a b c d) k

def avg (X : Blocks F.n k) (a : S) : k :=
  ∑ b, ∑ c, (F.d b : k) * F.d c * (X (a,b,c)).trace

def averageTrace (a b e : S) (i j : Fin (F.n (a,b,e)))
    (M : ∀ c d, Matrix (F.Left a b c d) (F.Left a b c d) k) : k :=
  ∑ c, ∑ d, (F.d c : k) * F.d d *
     ∑ r : Fin (F.n (e,c,d)), M c d ⟨e,i,r⟩ ⟨e,j,r⟩

theorem mass_pos (a : S) : 0 < F.mass :=
  Finset.sum_pos' (fun _ _ => Nat.zero_le _)
    ⟨a,Finset.mem_univ a,pow_pos (F.pos a) 2⟩

theorem weight_mass (e : S) : (∑ c, ∑ d, (F.d c : k) * F.d d * F.n (e,c,d)) =
    (F.d e : k) * F.mass := by
  have hw := F.weight e
  unfold w degree at hw
  have he (c d : S) : F.n (e,c,d) * F.d c * F.d d = F.d c * F.d d * F.n (e,c,d) := by ring
  simp only [he] at hw
  simpa only [Nat.cast_sum,Nat.cast_mul] using congrArg (Nat.cast : ℕ → k) hw

variable [DecidableEq S]

def leftDiff (X : Blocks F.n k) (a b c d : S) :=
  variation F.n (fun e => (a,b,e)) (fun e => (e,c,d)) X

def rightDiff (X : Blocks F.n k) (a b c d : S) :=
  variation F.n (fun f => (b,c,f)) (fun f => (a,f,d)) X

theorem left_component (X : Blocks F.n k) (a b c d e : S)
    (i j : Fin (F.n (a,b,e))) :
    (∑ r : Fin (F.n (e,c,d)), F.leftDiff X a b c d ⟨e,i,r⟩ ⟨e,j,r⟩) =
      (F.n (e,c,d) : k) * X (a,b,e) i j +
      (if i = j then 1 else 0) * (X (e,c,d)).trace := by
  simp only [leftDiff,variation,blockDiagonal'_apply_eq,Matrix.add_apply,
    Matrix.kronecker_apply,Matrix.one_apply,ite_true,mul_one,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Matrix.trace,diag_apply,Finset.mul_sum]

theorem left_partial (X : Blocks F.n k) (a b e : S)
    (i j : Fin (F.n (a,b,e))) :
    F.averageTrace a b e i j (F.leftDiff X a b) =
      (F.d e : k) * F.mass * X (a,b,e) i j +
        (if i = j then 1 else 0) * F.avg X e := by
  unfold averageTrace avg
  simp only [left_component,mul_add,Finset.sum_add_distrib]
  congr 1
  · rw [← F.weight_mass]
    simp only [Finset.sum_mul,mul_assoc]
  · simp only [Finset.mul_sum,mul_left_comm (if i = j then (1 : k) else 0)]

/-- The two partial trace equations of the regular object, evaluated on
the sum of the two infinitesimal insertions at the right-hand tree. -/
def Averaging (M : F.Associator k) : Prop :=
  ∀ (X : Blocks F.n k) (a b e : S) (i j : Fin (F.n (a,b,e))),
    F.averageTrace a b e i j
        (fun c d => M.inv a b c d * F.rightDiff X a b c d * M.m a b c d) =
      (if i = j then 1 else 0) * (F.d e : k) *
        (F.avg X a / F.d a + F.avg X b / F.d b)

def LeftInverse (M : F.Associator k) : Prop :=
  ∀ a b c d, M.inv a b c d * M.m a b c d = 1

def Cocycle (M : F.Associator k) (X : Blocks F.n k) : Prop :=
  ∀ a b c d, F.rightDiff X a b c d * M.m a b c d =
      M.m a b c d * F.leftDiff X a b c d

/-- Averaging gives the explicit scalar primitive of a 2-cocycle. -/
theorem coboundary [CharZero k] (M : F.Associator k) (hm : F.LeftInverse M)
    (ha : F.Averaging M) (X : Blocks F.n k) (hx : F.Cocycle M X) :
    ∃ z : S → k, ∀ l, X l = diff z l • 1 := by
  let z := fun a => F.avg X a / F.d a / F.mass
  refine ⟨z,?_⟩
  rintro ⟨a,b,e⟩
  ext i j
  have he (c d : S) :
      M.inv a b c d * F.rightDiff X a b c d * M.m a b c d = F.leftDiff X a b c d := by
    rw [Matrix.mul_assoc,hx,← Matrix.mul_assoc,hm,Matrix.one_mul]
  have h := ha X a b e i j
  simp only [he,left_partial] at h
  have hd (w : S) : (F.d w : k) ≠ 0 := Nat.cast_ne_zero.mpr (F.pos w).ne'
  have ht : (F.mass : k) ≠ 0 := Nat.cast_ne_zero.mpr (F.mass_pos a).ne'
  rw [Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  apply mul_left_cancel₀ (mul_ne_zero (hd e) ht)
  rw [eq_sub_of_add_eq h]
  unfold diff z
  field_simp [hd,ht]
  <;> ring

end LeanK6.Rigidity.Rules
