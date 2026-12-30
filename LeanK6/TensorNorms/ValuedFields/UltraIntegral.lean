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

public import LeanK6.TensorNorms.ValuedFields.UltraPolynomial
public import LeanK6.TensorNorms.ValuedFields.LocalExtension
public import LeanK6.TensorNorms.Orthogonality.OrthogonalProjection

@[expose] public section

/-!
# Bounded polynomial compactness and integral change of coordinates

In the valued extension of §5, a countable system of polynomial equations
and additive valuation bounds has a simultaneous solution if every finite
subsystem has a solution over the initial field with prescribed coordinate
bounds. For each coordinate the bound must be independent of the finite
subsystem. In particular this argument requires bounded gauge entries.
-/

noncomputable section
namespace LeanK6.Ultra

open Filter MvPolynomial LeanK6.Orthogonal
open LeanK6.GroundField LeanK6.TracePairing LeanK6.PartialTrace
open scoped NNReal Kronecker

variable (p : ℕ) [Fact p.Prime] {σ ι κ τ υ : Type*}

/-- The valued scalar field satisfies the hypotheses for orthogonal projection and
duality. -/
theorem local_balls : ScalarBalls (ν p) := fun x t h => local_spherical p x t h

/-- Coordinatewise bounds need only be eventual, and may vary between
coordinates. In particular the original sequence need not be bounded
at the exceptional indices. -/
theorem bounded_of_local {x : ℕ → PadicAlgCl p} {t : WithTop ℝ}
    (h : ∀ᶠ n in U, t ≤ localValue p (x n)) : x ∈ bounded (PadicAlgCl p) := by
  refine ⟨radiusTop p t,?_⟩
  filter_upwards [h] with n hn
  have hb := (le_ν_iff_top p (base _ (x n)) t).mp (by rwa [ν_base])
  rwa [mag,value_base] at hb

theorem eval_lower (x : σ → bounded (PadicAlgCl p)) (P : MvPolynomial σ (PadicAlgCl p))
    (t : WithTop ℝ) (h : ∀ᶠ n in U, t ≤ localValue p (eval (atIndex n ∘ x) P)) :
    t ≤ ν p (P.eval₂ (base _) (reduce _ ∘ x)) := by
  rw [← reduce_eval]
  apply le_ν_reduce
  filter_upwards [h] with n hn
  rwa [← atIndex_apply,atIndex_eval]

/-- Countable-exhaustion form of simultaneous transfer. No finite bound
is shared across the coordinates, equations or valuation constraints.
Each must hold eventually along the given sequence of finite systems. -/
theorem transfer (x : ℕ → σ → PadicAlgCl p)
    (hb : ∀ i, ∃ t : WithTop ℝ, ∀ᶠ n in atTop, t ≤ localValue p (x n i))
    (P Q : ι → MvPolynomial σ (PadicAlgCl p))
    (R : κ → MvPolynomial σ (PadicAlgCl p)) (r : κ → WithTop ℝ)
    (hE : ∀ i, ∀ᶠ n in atTop, eval (x n) (P i) = eval (x n) (Q i))
    (hR : ∀ i, ∀ᶠ n in atTop, r i ≤ localValue p (eval (x n) (R i))) :
    ∃ y : σ → Local p,
      (∀ i, (P i).eval₂ (base _) y = (Q i).eval₂ (base _) y) ∧
      (∀ i, r i ≤ ν p ((R i).eval₂ (base _) y)) ∧
      (∀ i t, (∀ᶠ n in U, t ≤ localValue p (x n i)) → t ≤ ν p (y i)) := by
  choose t ht using hb
  let X : σ → bounded (PadicAlgCl p) := fun i =>
    ⟨fun n => x n i,bounded_of_local p ((ht i).filter_mono Nat.hyperfilter_le_atTop)⟩
  exact ⟨reduce _ ∘ X,
    fun i => reduce_equation X _ _ ((hE i).filter_mono Nat.hyperfilter_le_atTop),
    fun i => eval_lower p X _ _ ((hR i).filter_mono Nat.hyperfilter_le_atTop),
    fun i a ha => le_ν_reduce p (X i) a ha⟩

/-- Increasing finite exhaustion, including empty and finite lists. -/
theorem exhaustion (σ : Type*) [Countable σ] :
    ∃ F : ℕ → Finset σ, Monotone F ∧ ∀ i, ∀ᶠ n in atTop, i ∈ F n := by
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat σ
  let h (n : ℕ) : (f ⁻¹' Set.Iic n).Finite := (Set.finite_Iic n).preimage hf.injOn
  refine ⟨fun n => (h n).toFinset,?_,?_⟩
  · intro m n hmn i hi
    exact (h n).mem_toFinset.mpr (le_trans (show f i ≤ m from (h m).mem_toFinset.mp hi) hmn)
  · intro i
    filter_upwards [eventually_ge_atTop (f i)] with n hn
    exact (h n).mem_toFinset.mpr hn

/-- Bounded finite satisfiability gives a simultaneous solution in the valued extension.
Each coordinate bound b is uniform in the finite subsystem. -/
theorem compactness [Countable σ] [Countable ι] [Countable κ]
    (b : σ → WithTop ℝ) (P Q : ι → MvPolynomial σ (PadicAlgCl p))
    (R : κ → MvPolynomial σ (PadicAlgCl p)) (r : κ → WithTop ℝ)
    (h : ∀ (S : Finset σ) (I : Finset ι) (J : Finset κ), ∃ x : σ → PadicAlgCl p,
      (∀ i ∈ S, b i ≤ localValue p (x i)) ∧
      (∀ i ∈ I, eval x (P i) = eval x (Q i)) ∧
      (∀ j ∈ J, r j ≤ localValue p (eval x (R j)))) :
    ∃ y : σ → Local p,
      (∀ i, b i ≤ ν p (y i)) ∧
      (∀ i, (P i).eval₂ (base _) y = (Q i).eval₂ (base _) y) ∧
      (∀ j, r j ≤ ν p ((R j).eval₂ (base _) y)) := by
  obtain ⟨S,_,hs⟩ := exhaustion σ
  obtain ⟨I,_,hi⟩ := exhaustion ι
  obtain ⟨J,_,hj⟩ := exhaustion κ
  choose x hx using fun n => h (S n) (I n) (J n)
  have hb (i) : ∀ᶠ n in atTop, b i ≤ localValue p (x n i) :=
    (hs i).mono (fun n hn => (hx n).1 i hn)
  obtain ⟨y,hE,hR,hy⟩ := transfer p x (fun i => ⟨b i,hb i⟩) P Q R r
    (fun i => (hi i).mono (fun n hn => (hx n).2.1 i hn))
    (fun i => (hj i).mono (fun n hn => (hx n).2.2 i hn))
  exact ⟨y,fun i => hy i _ ((hb i).filter_mono Nat.hyperfilter_le_atTop),hE,hR⟩

/-- The matrices of a change of basis may include tensor products. Eventual integrality of
lattice entries implies integrality after reduction even when individual factors have
denominators. -/
theorem change_integral [Fintype κ] [Fintype τ]
    (C : Matrix ι κ (bounded (PadicAlgCl p)))
    (A : Matrix κ τ (bounded (PadicAlgCl p)))
    (D : Matrix τ υ (bounded (PadicAlgCl p)))
    (h : ∀ i j, ∀ᶠ n in atTop,
      0 ≤ localValue p ((C.map (atIndex n) * A.map (atIndex n) * D.map (atIndex n)) i j)) :
    ∀ i j, 0 ≤ ν p ((C.map (reduce _) * A.map (reduce _) * D.map (reduce _)) i j) := by
  intro i j
  rw [← Matrix.map_mul (L := C) (M := A) (f := reduce (PadicAlgCl p)),
      ← Matrix.map_mul (L := C*A) (M := D) (f := reduce (PadicAlgCl p)), Matrix.map_apply]
  apply le_ν_reduce
  filter_upwards [(h i j).filter_mono Nat.hyperfilter_le_atTop] with n hn
  rwa [← atIndex_apply,RingHom.map_matrix_mul,Matrix.map_mul]

/-- The two eventual inverse identities descend to L when the entries of A and its inverse
are bounded. -/
theorem change_inverse [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (C : Matrix ι κ (bounded (PadicAlgCl p)))
    (D : Matrix κ ι (bounded (PadicAlgCl p)))
    (h : ∀ᶠ n in atTop,
      C.map (atIndex n) * D.map (atIndex n) = 1 ∧ D.map (atIndex n) * C.map (atIndex n) = 1) :
    C.map (reduce _) * D.map (reduce _) = 1 ∧ D.map (reduce _) * C.map (reduce _) = 1 := by
  have hi := h.filter_mono Nat.hyperfilter_le_atTop
  exact ⟨reduce_inverse _ _ (hi.mono fun _ hn => hn.1),
    reduce_inverse _ _ (hi.mono fun _ hn => hn.2)⟩

end LeanK6.Ultra
