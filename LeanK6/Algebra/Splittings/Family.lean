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

public import LeanK6.Algebra.Splittings.Units
public import LeanK6.TensorNorms.Filtrations.Read

public section

/-! # The simple summands and their coordinate inclusions and projections -/

noncomputable section
namespace LeanK6.Power.Half
open Matrix LeanK6.GroundField Module
open scoped Kronecker

variable {K : Type*} [Field K] {ι J : Type*} [Fintype ι] [Fintype J]
  {t : Table ι} {x : Slot ι → K} {T : Table J}
  {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
variable {n : ℕ} {d : Fin n → ℕ} [∀ j, NeZero (d j)]

/-- Any choice of splitting for each multiplicity space works,
including one based on an orthonormal basis of its image. -/
@[expose, implicit_reducible] def Pieces.packetFor {I : Type*} [Fintype I] {A : ι → Matrix V V K} {c : ι → I → I → K}
    (R : Pieces A c J) (D : ∀ a, Cut (R.E a)) : Packet A c := by
  refine ⟨fun a => (D (R.tag a)).rank,fun a => R.i a * (D (R.tag a)).i,
    fun a => (D (R.tag a)).p * R.p a,?_,?_,?_,fun h a b => R.entry h a b D⟩
  · rw [← R.total]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Matrix.mul_assoc,Matrix.mul_assoc (R.i a) (D _).i,(D _).ip,R.lift]
  · intro a
    rw [← Matrix.mul_assoc,Matrix.mul_assoc (D _).p,R.split,(D _).contract]
  · intro a b hab
    rw [← Matrix.mul_assoc,Matrix.mul_assoc (D _).p,R.disjoint a b hab,
      Matrix.mul_zero,Matrix.zero_mul]

@[expose] def reform (u : ι → BlockIx d → K) (h : ι) (a b : Atom d) : K :=
  ∑ k, u h k * atomCoeff K k a b

@[expose, implicit_reducible] def restrict (R : Action (matrixTable d) K V) (D : ∀ a, Cut (R.pieces.E a))
    (u : ι → BlockIx d → K) : Packet (fun h => R.eval (u h)) (reform u) := by
  let Q := R.pieces.packetFor D
  refine ⟨Q.m,Q.inc,Q.proj,Q.total,Q.split,Q.disjoint,?_⟩
  intro h a b i j
  change (Q.proj a * (∑ k, u h k • R.mat k) * Q.inc b) i j = _
  simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul,Q.entries]
  by_cases he : i.val = j.val
  · simp only [ite_eq_left he]; rfl
  · simp [he]

end LeanK6.Power.Half

namespace LeanK6.LocalBridge
open Matrix
variable {K : Type*} [Field K]
variable {H Z : Type*} [Fintype H] [Fintype Z] [DecidableEq Z]

/-- A finite family of columns and composition-dual rows for a module.
Only the sum of the rank projections and column intertwining are needed. -/
structure SplitFamily (A : H → Matrix Z Z K) {q : ℕ} {rank : Fin q → ℕ}
    (S : ∀ y, H → Matrix (Fin (rank y)) (Fin (rank y)) K) where
  cols : ℕ
  label : Fin cols → Fin q
  col : ∀ b, Matrix Z (Fin (rank (label b))) K
  row : ∀ b, Matrix (Fin (rank (label b))) Z K
  total : (∑ b, col b * row b) = 1
  equiv : ∀ b h, A h * col b = col b * S (label b) h

variable {A : H → Matrix Z Z K} {q : ℕ} {rank : Fin q → ℕ}
variable {S : ∀ y, H → Matrix (Fin (rank y)) (Fin (rank y)) K}

omit [Fintype H] in
/-- Insert the splitting of the identity once. -/
theorem split_action (D : SplitFamily A S) (h : H) :
    A h = ∑ b, D.col b * S (D.label b) h * D.row b := by
  calc
    _ = A h * (∑ b, D.col b * D.row b) := by rw [D.total, Matrix.mul_one]
    _ = _ := by
      rw [Matrix.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Matrix.mul_assoc, D.equiv]

end LeanK6.LocalBridge
namespace LeanK6.TraceBounds.Center

open LeanK6.GroundField LeanK6.LocalBridge LeanK6.Power.Half Matrix
open scoped Kronecker

variable {K : Type*} [Field K] {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
  {V : Type*} [Fintype V] [DecidableEq V]
  {ι : Type*} [Fintype ι]

/-- The matrix of one generator restricted to one simple block. -/
@[expose] def simple (u : ι → BlockIx d → K) (i : Fin n) (h : ι) :
    Matrix (Fin (d i)) (Fin (d i)) K :=
  Matrix.of fun r s => reform u h ⟨i,r⟩ ⟨i,s⟩

omit [∀ i, NeZero (d i)] [Fintype ι] in
theorem off (u : ι → BlockIx d → K) (h : ι) {i j : Fin n} (hij : i ≠ j)
    (r : Fin (d i)) (s : Fin (d j)) :
    reform u h ⟨i,r⟩ ⟨j,s⟩ = 0 := by
  apply Finset.sum_eq_zero
  intro k _
  have hn : ¬ ((⟨i,r⟩ : Atom d) = ⟨k.1,k.2.1⟩ ∧ (⟨j,s⟩ : Atom d) = ⟨k.1,k.2.2⟩) :=
    fun h => hij ((congrArg Sigma.fst h.1).trans (congrArg Sigma.fst h.2).symm)
  simp only [atomCoeff,ite_eq_right hn,mul_zero]

variable (R : Action (matrixTable d) K V) (D : ∀ a, Cut (R.pieces.E a))

abbrev Labels := Σ i, Fin (D i).rank

@[expose] def col (b : Labels R D) : Matrix V (Fin (d b.1)) K :=
  Matrix.of fun z s => (R.pieces.packetFor D).inc ⟨b.1,s⟩ z b.2

@[expose] def row (b : Labels R D) : Matrix (Fin (d b.1)) V K :=
  Matrix.of fun s z => (R.pieces.packetFor D).proj ⟨b.1,s⟩ b.2 z

theorem total : ∑ b : Labels R D, col R D b * row R D b = 1 := by
  rw [← (R.pieces.packetFor D).total, Fintype.sum_sigma, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  ext z w
  simp only [Matrix.sum_apply, Matrix.mul_apply, col, row, Matrix.of_apply]
  exact Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun (c : Fin (D i).rank) (j : Fin (d i)) =>
      (R.pieces.packetFor D).inc ⟨i,j⟩ z c * (R.pieces.packetFor D).proj ⟨i,j⟩ c w)

omit [Fintype ι] in
theorem equiv (u : ι → BlockIx d → K) (h : ι) (b : Labels R D) :
    R.eval (u h) * col R D b = col R D b * simple u b.1 h := by
  obtain ⟨i,l⟩ := b
  let P := restrict R D u
  ext z s
  change (R.eval (u h) * P.inc ⟨i,s⟩) z l = _
  have step : R.eval (u h) * P.inc ⟨i,s⟩ =
      ∑ a, P.inc a * (P.proj a * R.eval (u h) * P.inc ⟨i,s⟩) := by
    simp only [← Matrix.mul_assoc, ← Matrix.sum_mul, P.total, Matrix.one_mul]
  rw [step,Fintype.sum_sigma,Fintype.sum_eq_single i]
  · simp only [Matrix.sum_apply, Matrix.mul_apply, P.entries, Fin.val_inj]
    simp only [mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    rfl
  · intro j hj
    apply Finset.sum_eq_zero
    intro r _
    ext a c
    simp [Matrix.mul_apply,P.entries,off u h hj]

theorem row_col (i : Fin n) (a b : Fin (D i).rank) :
    row R D ⟨i,a⟩ * col R D ⟨i,b⟩ = if a = b then 1 else 0 := by
  let P := R.pieces.packetFor D
  ext r s
  change (P.proj ⟨i,r⟩ * P.inc ⟨i,s⟩) a b = _
  by_cases h : r = s
  · subst s
    rw [P.split,Matrix.one_apply]
    split <;> simp_all
  · have hn : (⟨i,r⟩ : Atom d) ≠ ⟨i,s⟩ := by simpa
    rw [P.disjoint _ _ hn]
    split <;> simp [h]

theorem row_col_off (a b : Labels R D) (h : a.1 ≠ b.1) :
    row R D a * col R D b = 0 := by
  let P := R.pieces.packetFor D
  ext r s
  change (P.proj ⟨a.1,r⟩ * P.inc ⟨b.1,s⟩) a.2 b.2 = _
  rw [P.disjoint _ _ (fun e => h (congrArg (fun t : Atom d => t.1) e))]
  rfl

/-- The rows and columns are precisely the multiplicity basis selected
by D. The equations row_col and row_col_off express that they are dual. -/
@[expose] def family (u : ι → BlockIx d → K) :
    SplitFamily (fun h => R.eval (u h)) (simple u) := by
  let e := (Fintype.equivFin (Labels R D)).symm
  exact ⟨_,fun b => (e b).1, fun b => col R D (e b), fun b => row R D (e b),
    (e.sum_comp (fun b => col R D b * row R D b)).trans (total R D),
    fun b h => equiv R D u h (e b)⟩

end LeanK6.TraceBounds.Center
