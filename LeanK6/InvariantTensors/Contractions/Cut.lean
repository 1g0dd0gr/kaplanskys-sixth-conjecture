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

public import LeanK6.InvariantTensors.Contractions.Graph

@[expose] public section

/-!
# Cyclic contractions and matrix powers (§5.2)

The value of a contraction is a finite sum of products of tensor entries, allowing
empty wire index sets. Cyclically rewiring copies gives the trace of a matrix power.
-/

noncomputable section
namespace LeanK6.IntegralTensors
open Wiring
variable {K : Type*} [CommSemiring K]

section Cyclic
variable {I : Type*}

def cons {n : ℕ} (x : I) (q : Fin n → I) : Fin (n+1) → I :=
  Fin.cons (α := fun _ => I) x q

def snoc {n : ℕ} (q : Fin n → I) (x : I) : Fin (n+1) → I :=
  Fin.snoc (α := fun _ => I) q x

private theorem snoc_step {n : ℕ} (x y : I) (q : Fin n → I) (j : Fin (n+1)) :
    snoc (cons x q) y j.succ = snoc q y j := by
  induction j using Fin.lastCases with
  | last => simp [snoc]
  | cast j => rw [Fin.succ_castSucc]; simp only [snoc,Fin.snoc_castSucc,cons,Fin.cons_succ]

private theorem snoc_front {n : ℕ} (x y : I) (q : Fin n → I) :
    snoc (cons x q) y 0 = x := by
  simp [snoc,cons]

variable [Fintype I] [DecidableEq I]

/-- Matrix entries of a positive power are sums over all paths with
the stated endpoints. -/
theorem matrix_paths (A : Matrix I I K) (n : ℕ) (x y : I) :
    (A ^ (n+1)) x y =
      ∑ q : Fin n → I, ∏ j : Fin (n+1), A (cons x q j) (snoc q y j) := by
  induction n generalizing x with
  | zero =>
    have hl : (0 : Fin 1) = Fin.last 0 := rfl
    have h0 (q : Fin 0 → I) : snoc q y 0 = y := by
      rw [hl]
      exact Fin.snoc_last _ _
    simp [h0,cons]
  | succ n ih =>
    rw [pow_succ',Matrix.mul_apply,← (Fin.consEquiv (fun _ : Fin (n+1) => I)).sum_comp,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [ih, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    change A x z * _ =
      ∏ j, A (cons x (cons z q) j) (snoc (cons z q) y j)
    rw [Fin.prod_univ_succ (n := n+1),snoc_front]
    congr 1
    · apply Fintype.prod_congr
      intro j
      rw [snoc_step]
      simp [cons]

theorem cycle_sum (A : Matrix I I K) (n : ℕ) :
    (∑ q : Fin (n+1) → I, ∏ j, A (q j) (q (advance j))) =
      Matrix.trace (A ^ (n+1)) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => I)).sum_comp, Fintype.sum_prod_type,
      Matrix.trace]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Matrix.diag_apply, matrix_paths]
  refine Finset.sum_congr rfl fun q _ => ?_
  apply Fintype.prod_congr
  intro j
  change A (cons x q j) (cons x q (advance j)) = A (cons x q j) (snoc q x j)
  induction j using Fin.lastCases with
  | last => simp [cons,snoc]
  | cast j => simp [cons,snoc]

end Cyclic

section Networks
variable {V E : Type*} {I : E → Type*}

/-- In-degrees and out-degrees need not agree. First index argument supplies
the incoming labels, second the outgoing labels. -/
abbrev Entries (V : Type*) {E : Type*} (I : E → Type*) (K : Type*) :=
  V → ((e : E) → I e) → ((e : E) → I e) → K

/-- A tensor's value only uses its own ports. -/
def UsesPorts (G : Wiring V E) (A : Entries V I K) : Prop :=
  ∀ (v : V) (x x' y y' : ∀ e, I e),
    (∀ e, G.dst e = v → x e = x' e) →
    (∀ e, G.src e = v → y e = y' e) → A v x y = A v x' y'

variable [DecidableEq E]

/-- One edge type for each sheet, with unchanged index sets. -/
abbrev sheets (I : E → Type*) (n : ℕ) (z : Fin (n+1) × E) := I z.2

def copies (A : Entries V I K) (a : E) (n : ℕ) :
    Entries (Fin (n+1) × V) (sheets I n) K :=
  fun z x y => A z.2 (fun e => x (if e = a then advance z.1 else z.1,e))
    (fun e => y (z.1,e))

omit [CommSemiring K] in
theorem UsesPorts.copies_uses {G : Wiring V E} {A : Entries V I K}
    (hA : UsesPorts G A) (a : E) (n : ℕ) : UsesPorts (G.cycle a n) (copies A a n) := by
  rintro ⟨i,v⟩ x x' y y' hx hy
  apply hA
  · intro e he
    apply hx
    by_cases heq : e = a
    · subst e
      simp [Wiring.cycle,he]
    · simp [Wiring.cycle,he,heq]
  · intro e he
    apply hy
    simp [Wiring.cycle,he]

variable [Fintype V] [Fintype E] [∀ e, Fintype (I e)]

def contract (A : Entries V I K) : K :=
  ∑ x : ∀ e, I e, ∏ v, A v x x

abbrev Other (I : E → Type*) (a : E) := ∀ e : {e // e ≠ a}, I e.1

def cutMatrix (A : Entries V I K) (a : E) : Matrix (I a) (I a) K :=
  Matrix.of fun i j => ∑ w : Other I a, ∏ v, A v
    ((Equiv.piSplitAt a I).symm (j,w)) ((Equiv.piSplitAt a I).symm (i,w))

theorem contract_eq_trace (A : Entries V I K) (a : E) :
    contract A = Matrix.trace (cutMatrix A a) := by
  unfold contract
  rw [← (Equiv.piSplitAt a I).symm.sum_comp, Fintype.sum_prod_type]
  rfl

def splitAssignments (I : E → Type*) (a : E) (n : ℕ) :
    (∀ e, sheets I n e) ≃ ((Fin (n+1) → I a) × (Fin (n+1) → Other I a)) where
  toFun x := (fun i => x (i,a), fun i e => x (i,e.1))
  invFun z e := (Equiv.piSplitAt a I).symm (z.1 e.1,z.2 e.1) e.2
  left_inv x := by
    funext ⟨i,e⟩
    exact congrFun ((Equiv.piSplitAt a I).symm_apply_apply (fun j => x (i,j))) e
  right_inv z := by
    apply Prod.ext
    · funext i
      simp [Equiv.piSplitAt_symm_apply]
    · funext i e
      simp [Equiv.piSplitAt_symm_apply,e.property]

theorem copies_eq_power_trace [∀ e, DecidableEq (I e)] (A : Entries V I K) (a : E) (n : ℕ) :
    contract (copies A a n) = Matrix.trace ((cutMatrix A a) ^ (n+1)) := by
  unfold contract
  rw [← (splitAssignments I a n).symm.sum_comp, Fintype.sum_prod_type,
     ← cycle_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [cutMatrix,Matrix.of_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Fintype.prod_prod_type]
  apply Fintype.prod_congr
  intro i
  apply Fintype.prod_congr
  intro v
  unfold copies
  congr 1
  funext e
  by_cases he : e = a
  · subst e
    simp [splitAssignments,Equiv.piSplitAt_symm_apply]
  · simp [splitAssignments,Equiv.piSplitAt_symm_apply,he]

end Networks
end LeanK6.IntegralTensors
