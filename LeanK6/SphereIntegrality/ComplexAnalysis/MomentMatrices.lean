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
public import LeanK6.SphereIntegrality.ComplexAnalysis.Tube
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Vandermonde

@[expose] public section
noncomputable section
namespace SphereIntegrality
open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 6200
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Tilt
open Metric Set Module Matrix
open scoped Classical ContDiff
namespace ComplexAnalysis
variable {ι : Type} [Fintype ι] {k : ℕ} {u w : ι → ℂ}

def hankel (k : ℕ) (a : ℕ → ℂ) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of (fun i j => a (i.val + j.val))

def sums (u w : ι → ℂ) (j : ℕ) : ℂ := ∑ i, w i * u i ^ j

def powers (k : ℕ) (u : ι → ℂ) : Matrix ι (Fin k) ℂ := Matrix.of fun i j => u i ^ j.val

theorem hankel_factor [DecidableEq ι] (k : ℕ) (u w : ι → ℂ) :
    hankel k (sums u w) = ((powers k u)ᵀ * diagonal w) * powers k u := by
  ext i j
  rw [Matrix.mul_apply,hankel,of_apply,sums]
  apply Finset.sum_congr rfl
  intro a _
  rw [Matrix.mul_diagonal,transpose_apply,powers,of_apply,of_apply,pow_add]
  ring

theorem hankel_rank (h : (hankel k (sums u w)).det ≠ 0) : k ≤ Fintype.card ι := by
  rw [hankel_factor] at h
  simpa only [rank_of_det_ne_zero h,Fintype.card_fin] using
    (rank_mul_le_left ((powers k u)ᵀ * diagonal w) (powers k u)).trans (rank_le_card_width _)

theorem hankel_reindex (e : Fin k ≃ ι) (u w : ι → ℂ) :
    hankel k (sums u w) = hankel k (sums (u ∘ e) (w ∘ e)) := by
  congr 1
  funext j
  exact (e.sum_comp (fun i => w i * u i ^ j)).symm

theorem hankel_exact (a : Fintype.card ι = k) :
    (hankel k (sums u w)).det ≠ 0 ↔ Function.Injective u ∧ ∀ i, w i ≠ 0 := by
  let e := (Fintype.equivFinOfCardEq a).symm
  rw [hankel_reindex e,hankel_factor,
    show powers k (u ∘ e) = vandermonde (u ∘ e) from rfl,
    det_mul,det_mul,det_transpose,det_diagonal]
  simp only [ne_eq,mul_eq_zero,Finset.prod_eq_zero_iff,Finset.mem_univ,true_and,not_or,not_exists]
  simp only [← ne_eq,det_vandermonde_ne_zero_iff]
  exact ⟨fun h => ⟨fun i j t => by
    obtain ⟨p,rfl⟩ := e.surjective i
    obtain ⟨q,rfl⟩ := e.surjective j
    exact congrArg e (h.2 t),fun i => by
      obtain ⟨p,rfl⟩ := e.surjective i
      exact h.1.2 p⟩,fun h => ⟨⟨h.1.comp e.injective,fun _ => h.2 _⟩,h.1.comp e.injective⟩⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {x : E}

theorem Hol.det [DecidableEq ι] {M : E → Matrix ι ι ℂ} (k : ∀ i j, Hol (fun y => M y i j) x) :
    Hol (fun y => (M y).det) x := by
  simp only [Matrix.det_apply']
  exact Hol.sum fun σ _ => (Hol.const _).mul (Hol.product fun i _ => k (σ i) i)

theorem hol_hankel {a : E → ℕ → ℂ} (h : ∀ j, Hol (fun y => a y j) x) (k : ℕ) :
    Hol (fun y => (hankel k (a y)).det) x :=
  Hol.det fun i j => h (i.val+j.val)

end ComplexAnalysis

end Tilt
end SphereIntegrality
end
