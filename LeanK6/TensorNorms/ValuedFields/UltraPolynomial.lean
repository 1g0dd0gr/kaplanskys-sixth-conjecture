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

public import LeanK6.TensorNorms.ValuedFields.UltraSequences
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.Matrix.Kronecker

@[expose] public section

/-!
# Polynomial identities and changes of coordinates in the limit

Each polynomial involves finitely many coordinates of a possibly infinite tuple. Its
eventual equation or bound therefore passes to the quotient of bounded sequences. For
mutually inverse coordinate changes and structural operations each matrix entry may
have its own bound.
-/

noncomputable section
namespace LeanK6.Ultra

open Filter MvPolynomial
open scoped NNReal Kronecker

variable {K : Type*} [NormedField K] {σ : Type*}

/-- Coefficients kept fixed along an exhaustion. -/
def constant (K : Type*) [NormedField K] : K →+* bounded K where
  toFun x := ⟨fun _ => x, ‖x‖₊, Eventually.of_forall fun _ => le_rfl⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem atIndex_constant (i : ℕ) : (atIndex i).comp (constant K) = RingHom.id K := rfl

theorem atIndex_eval (x : σ → bounded K) (P : MvPolynomial σ K) (i : ℕ) :
    atIndex i (P.eval₂ (constant K) x) = eval (atIndex i ∘ x) P := by
  rw [eval₂_comp_left,atIndex_constant,eval₂_id]

variable [IsUltrametricDist K]

theorem reduce_constant : (reduce K).comp (constant K) = base K := rfl

theorem reduce_eval (x : σ → bounded K) (P : MvPolynomial σ K) :
    reduce K (P.eval₂ (constant K) x) = P.eval₂ (base K) (reduce K ∘ x) := by
  rw [eval₂_comp_left,reduce_constant]

/-- Each equation may hold on its own ultrafilter member. There is no
requirement that infinitely many stage conditions hold at one stage. -/
theorem reduce_equation (x : σ → bounded K) (P Q : MvPolynomial σ K)
    (h : ∀ᶠ i in U, eval (atIndex i ∘ x) P = eval (atIndex i ∘ x) Q) :
    P.eval₂ (base K) (reduce K ∘ x) = Q.eval₂ (base K) (reduce K ∘ x) := by
  rw [← reduce_eval,← reduce_eval]
  apply reduce_eq_of_eventuallyEq
  filter_upwards [h] with i hi
  rw [← atIndex_apply,← atIndex_apply,atIndex_eval,atIndex_eval]
  exact hi

theorem reduce_zero (x : σ → bounded K) (P : MvPolynomial σ K)
    (h : ∀ᶠ i in U, eval (atIndex i ∘ x) P = 0) :
    P.eval₂ (base K) (reduce K ∘ x) = 0 := by
  have he := reduce_equation x P 0 (by simpa only [map_zero] using h)
  rwa [eval₂_zero] at he

/-- Every defining polynomial of a closed target vanishes on the limit,
provided the stage tuples eventually belong to that target. -/
theorem reduce_closed (x : σ → bounded K) (T : Set (σ → K))
    (h : ∀ᶠ i in U, atIndex i ∘ x ∈ T) (P : MvPolynomial σ K)
    (hP : ∀ y ∈ T, eval y P = 0) :
    P.eval₂ (base K) (reduce K ∘ x) = 0 :=
  reduce_zero x P (h.mono (fun _ hi => hP _ hi))

variable {ι κ τ υ : Type*}

/-- Entrywise eventual equality is enough for a whole matrix identity. -/
theorem reduce_matrix_eq (A B : Matrix ι κ (bounded K))
    (h : ∀ i j, ∀ᶠ n in U, atIndex n (A i j) = atIndex n (B i j)) :
    A.map (reduce K) = B.map (reduce K) := by
  ext i j
  exact reduce_eq_of_eventuallyEq (h i j)

theorem reduce_matrix (A B : Matrix ι κ (bounded K))
    (h : ∀ᶠ n in U, A.map (atIndex n) = B.map (atIndex n)) :
    A.map (reduce K) = B.map (reduce K) := by
  apply reduce_matrix_eq
  intro i j
  filter_upwards [h] with n hn
  exact congrArg (fun M => M i j) hn

/-- Both change-of-coordinate matrices must have bounded entries. An
eventual inverse alone without that bound would not suffice. -/
theorem reduce_inverse [Fintype κ] [DecidableEq ι]
    (A : Matrix ι κ (bounded K)) (B : Matrix κ ι (bounded K))
    (h : ∀ᶠ n in U, A.map (atIndex n) * B.map (atIndex n) = 1) :
    A.map (reduce K) * B.map (reduce K) = 1 := by
  have hh : ∀ᶠ n in U, (A*B).map (atIndex n) = (1 : Matrix ι ι (bounded K)).map (atIndex n) := by
    filter_upwards [h] with n hn
    rwa [Matrix.map_mul,Matrix.map_one _ (map_zero _) (map_one _)]
  have he := reduce_matrix _ _ hh
  rwa [Matrix.map_mul,Matrix.map_one _ (map_zero _) (map_one _)] at he

theorem reduce_change [Fintype κ] [Fintype τ] (C : Matrix ι κ (bounded K))
    (A : Matrix κ τ (bounded K)) (D : Matrix τ υ (bounded K)) (L : Matrix ι υ (bounded K))
    (h : ∀ᶠ n in U,
      L.map (atIndex n) = C.map (atIndex n) * A.map (atIndex n) * D.map (atIndex n)) :
    L.map (reduce K) = C.map (reduce K) * A.map (reduce K) * D.map (reduce K) := by
  have he := reduce_matrix L (C * A * D) (by simpa only [Matrix.map_mul] using h)
  exact he.trans ((Matrix.map_mul (L := C*A) (M := D) (f := reduce K)).trans
    (congrArg (fun Z => Z * D.map (reduce K)) (Matrix.map_mul (L := C) (M := A) (f := reduce K))))

/-- Input and output transformations may be tensor products of any finite arity. -/
theorem map_tensor {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (A : Matrix ι κ R) (B : Matrix τ υ R) :
    (A ⊗ₖ B).map f = (A.map f) ⊗ₖ (B.map f) := by
  ext i j
  exact map_mul f (A i.1 j.1) (B i.2 j.2)

/-- Identification of an arbitrary bounded output with a polynomial
expression in the limiting input components. -/
theorem reduce_composite (x : σ → bounded K) (P : MvPolynomial σ K) (y : bounded K)
    (h : ∀ᶠ i in U, atIndex i y = eval (atIndex i ∘ x) P) :
    reduce K y = P.eval₂ (base K) (reduce K ∘ x) := by
  rw [← reduce_eval]
  apply reduce_eq_of_eventuallyEq
  filter_upwards [h] with i hi
  rw [← atIndex_apply,← atIndex_apply,atIndex_eval]
  exact hi

/-- Polynomial valuation inequalities in multiplicative form. -/
theorem value_eval_le (x : σ → bounded K) (P : MvPolynomial σ K) (r : ℝ≥0)
    (h : ∀ᶠ i in U, ‖eval (atIndex i ∘ x) P‖₊ ≤ r) :
    value K (P.eval₂ (base K) (reduce K ∘ x)) ≤ r := by
  rw [← reduce_eval]
  apply value_reduce_le
  filter_upwards [h] with i hi
  rwa [← atIndex_apply,atIndex_eval]

/-- A presentation with any number of equations and inequalities.
Only their *individual* eventual validity is needed. -/
theorem simultaneous (x : σ → bounded K) (P Q : ι → MvPolynomial σ K)
    (R : κ → MvPolynomial σ K) (r : κ → ℝ≥0)
    (hE : ∀ i, ∀ᶠ n in atTop, eval (atIndex n ∘ x) (P i) = eval (atIndex n ∘ x) (Q i))
    (hB : ∀ j, ∀ᶠ n in atTop, ‖eval (atIndex n ∘ x) (R j)‖₊ ≤ r j) :
    (∀ i, (P i).eval₂ (base K) (reduce K ∘ x) = (Q i).eval₂ (base K) (reduce K ∘ x)) ∧
      ∀ j, value K ((R j).eval₂ (base K) (reduce K ∘ x)) ≤ r j :=
  ⟨fun i => reduce_equation _ _ _ ((hE i).filter_mono Nat.hyperfilter_le_atTop),
    fun j => value_eval_le _ _ _ ((hB j).filter_mono Nat.hyperfilter_le_atTop)⟩

end LeanK6.Ultra
