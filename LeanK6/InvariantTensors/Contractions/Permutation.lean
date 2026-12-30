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

public import LeanK6.InvariantTensors.Contractions.Polarization

@[expose] public section

/-!
# Unitriangular saturation for several colors of tensor factors (§5.3)

Choose the maximal length of a decreasing subsequence ending at each slot.
Permutations retained after straightening can be distinguished using entries
of their tensor-permutation matrices on these words, even over positive
residue characteristic. We prove this for a product of general linear groups.
-/

noncomputable section
namespace LeanK6.IntegralTensors
open LeanK6.GroundField LeanK6.TracePairing
namespace Permutation

variable {k d : ℕ}

/-- A decreasing subsequence ending at position i, of length m+1. -/
inductive Ends (σ : Equiv.Perm (Fin k)) : Fin k → ℕ → Prop where
  | one (i) : Ends σ i 0
  | step {i j m} (chain : Ends σ i m) (h : i < j) (e : σ j < σ i) : Ends σ j (m+1)

def Retained (d : ℕ) (σ : Equiv.Perm (Fin k)) : Prop := ∀ i m, Ends σ i m → m < d

def LexSmaller (τ σ : Equiv.Perm (Fin k)) : Prop :=
  ∃ j, τ j < σ j ∧ ∀ i, i < j → τ i = σ i

namespace Retained
variable {σ τ : Equiv.Perm (Fin k)}

open Classical in
def depth (σ : Equiv.Perm (Fin k)) (d : ℕ) (i : Fin k) :=
  Nat.findGreatest (Ends σ i) d

theorem ends_depth (σ : Equiv.Perm (Fin k)) (d : ℕ) (i : Fin k) :
    Ends σ i (depth σ d i) := by
  classical
  exact Nat.findGreatest_spec (Nat.zero_le d) (Ends.one i)

def color (h : Retained d σ) (i : Fin k) : Fin d :=
  ⟨depth σ d i, h _ _ (ends_depth σ d i)⟩

theorem increasing (h : Retained d σ) {i j : Fin k}
    (hij : i < j) (he : h.color i = h.color j) : σ i < σ j := by
  classical
  by_contra! hle
  have hlt : σ j < σ i :=
    lt_of_le_of_ne hle (fun e => hij.ne (σ.injective e.symm))
  have hc := Ends.step (ends_depth σ d i) hij hlt
  have hs : depth σ d i + 1 ≤ depth σ d j :=
    Nat.le_findGreatest (h _ _ hc).le hc
  have hh : depth σ d i = depth σ d j := congrArg Fin.val he
  omega

def act (σ : Equiv.Perm (Fin k)) (c : Fin k → Fin d) : Fin k → Fin d :=
  fun j => c (σ.symm j)

/-- In the permutation matrix indexed by words, test row σ(c) at column c.
Every lexicographically smaller permutation misses that row. -/
theorem distinguishes (h : Retained d σ) (hl : LexSmaller τ σ) :
    act τ h.color ≠ act σ h.color := by
  obtain ⟨j,hj,ha⟩ := hl
  intro he
  let i := σ.symm (τ j)
  have hc : h.color j = h.color i := by
    simpa only [act,Equiv.symm_apply_apply,i] using congrFun he (τ j)
  have hi : σ i = τ j := σ.apply_symm_apply _
  have hij : i < j := by
    rcases lt_trichotomy i j with lt | eq | gt
    · exact lt
    · exact False.elim (hj.ne (hi.symm.trans (congrArg σ eq)))
    exact False.elim (hj.not_ge ((h.increasing gt hc).le.trans_eq hi))
  exact hij.ne (τ.injective ((ha i hij).trans hi))

end Retained

/-- A list of distinct retained permutation tuples. Lexicographic order
on the tuples in descending order suffices: only one decreasing component
is required for each comparison. -/
structure Frame (n : ℕ) where
  factors : ℕ
  size : Fin factors → ℕ
  rank : Fin factors → ℕ
  perm : Fin n → ∀ t, Equiv.Perm (Fin (size t))
  valid : ∀ i t, Retained (rank t) (perm i t)
  ordered : ∀ i j, i < j → ∃ t, LexSmaller (perm j t) (perm i t)

namespace Frame

variable {n : ℕ} (F : Frame n)

abbrev Word := ∀ t, Fin (F.size t) → Fin (F.rank t)

def sample (i : Fin n) : F.Word := fun t => (F.valid i t).color

def applyPerm (i : Fin n) (x : F.Word) : F.Word :=
  fun t => Retained.act (F.perm i t) (x t)

open Classical in
def units (j : Fin n) (b c : F.Word) : ℤ :=
  if F.applyPerm j c = b then 1 else 0

def entry (i j : Fin n) := F.units j (F.applyPerm i (F.sample i)) (F.sample i)

theorem entry_diag (i : Fin n) : F.entry i i = 1 := by
  simp [entry,units]

theorem entry_zero {i j : Fin n} (hij : i < j) : F.entry i j = 0 := by
  classical
  obtain ⟨t,ht⟩ := F.ordered i j hij
  have h : F.applyPerm j (F.sample i) ≠ F.applyPerm i (F.sample i) := by
    intro he
    exact (F.valid i t).distinguishes ht (congrFun he t)
  simp [entry,units,h]

variable {K : Type*} [Field K]

def operator (a : Fin n → K) : Matrix F.Word F.Word K :=
  Matrix.of fun b c => ∑ j, (F.units j b c : K) * a j

def selected (a : Fin n → K) (i : Fin n) :=
  F.operator a (F.applyPerm i (F.sample i)) (F.sample i)

theorem solve (a : Fin n → K) (i : Fin n) :
    a i = F.selected a i + ∑ j ∈ Finset.Iio i, ((-F.entry i j : ℤ) : K) * a j := by
  have hs : F.selected a i = ∑ j ∈ Finset.Iic i, (F.entry i j : K) * a j := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    rw [F.entry_zero (lt_of_not_ge (mt Finset.mem_Iic.mpr hj))]
    simp
  rw [hs,Finset.Iic_eq_cons_Iio,Finset.sum_cons,F.entry_diag]
  simp only [Int.cast_one,one_mul,Int.cast_neg,neg_mul,Finset.sum_neg_distrib]
  rw [add_assoc,add_neg_cancel,add_zero]

theorem lower {p : ℕ} {v : K → ℝ} {C : ℝ}
    (hv : NormalizedAt p v) (ha : Nonarch v)
    (a : Fin n → K) (h : ∀ b c, AtLeast v C (F.operator a b c)) :
    ∀ i, AtLeast v C (a i) :=
  triangular_lower hv ha (fun i j => -F.entry i j) a (F.selected a)
    (fun _ => h _ _) (F.solve a)

end Frame
end Permutation

open Permutation
variable {L : Type*} [Field L] (f : AlgebraicClosure ℚ →+* L)
    (p : ℕ) [Fact p.Prime] (N : ℕ)

/-- Input after Schur-Weyl and straightening applied to each polarized
power. The entries are allowed to have different multinomial denominators.
The frame, number of factors, sizes, and rank data can all vary with m. -/
def StraightPowers (d D : ℕ) (x : PadicAlgCl p) : Prop :=
  ∀ m : ℕ, 0 < m →
    ∃ (n : ℕ) (F : Frame n) (a Z : Fin n → PadicAlgCl p),
      (∀ b c, PolarEntry (finiteValue p) d (m * D) (F.operator a b c)) ∧
      (∀ i, RibbonProduct f p N (Z i)) ∧ x ^ m = ∑ i, Z i * a i

theorem StraightPowers.to_polar {d D : ℕ} {x : PadicAlgCl p}
    (h : StraightPowers f p N d D x) : PolarRibbons f p N d D x := by
  intro m hm
  obtain ⟨n,F,a,Z,he,hZ,hx⟩ := h m hm
  exact ⟨n,fun i j => -F.entry i j,a,F.selected a,Z,fun _ => he _ _,F.solve a,hZ,hx⟩

theorem integral_of_straight_powers (hN : N ≠ 0)
    {d D : ℕ} {x : PadicAlgCl p} (h : StraightPowers f p N d D x) :
    AtLeast (finiteValue p) 0 x :=
  integral_of_polar_ribbons f p N hN (h.to_polar f p N)

theorem no_inverse_straight_powers (hN : N ≠ 0)
    {π : PadicAlgCl p} (hπ : π ≠ 0) (hpos : 0 < finiteValue p π)
    {t : ℕ} (ht : 0 < t) (d D : ℕ) :
    ¬ StraightPowers f p N d D ((π ^ t)⁻¹) :=
  fun h => no_inverse_uniformizer f p N hN hπ hpos ht d D (h.to_polar f p N)

end LeanK6.IntegralTensors
