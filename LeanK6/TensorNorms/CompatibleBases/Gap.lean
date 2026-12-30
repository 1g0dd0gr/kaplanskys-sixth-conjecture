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

public import LeanK6.TensorNorms.CompatibleBases.Values
public import Mathlib.LinearAlgebra.Matrix.Basis

/-!
# The  trace matrix and its inverse in the lattice bases
-/
@[expose] public section
noncomputable section
namespace LeanK6.Tower
open LeanK6.GroundField LeanK6.Ultra LeanK6.IntegralTensors LeanK6.IntegralTensors.Orbit
open LeanK6.Orthogonal Matrix Module Filter
set_option maxHeartbeats 130000

variable {X Y I J : Type} [AddCommGroup X] [AddCommGroup Y]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem trace_matrices {E : Type} [Field E] [Module E X] [Module E Y]
    (b : Basis I E X) (c : Basis J E Y) (e : Y ≃ₗ[E] Dual E X) :
    let P := Matrix.of fun i j => e (c j) (b i)
    let Q := Matrix.of fun j i => c.repr (e.symm (b.coord i)) j
    P * Q = 1 ∧ Q * P = 1 := by
  have hp : Matrix.of (fun i j => e (c j) (b i)) = b.dualBasis.toMatrix (c.map e) := by
    ext i j
    rw [Matrix.of_apply,Basis.toMatrix_apply,Basis.dualBasis_repr,Basis.map_apply]
  have hq : Matrix.of (fun j i => c.repr (e.symm (b.coord i)) j) =
      (c.map e).toMatrix b.dualBasis := by
    ext j i
    rw [Matrix.of_apply,Basis.toMatrix_apply,Basis.coe_dualBasis]
    rfl
  dsimp only
  rw [hp,hq]
  exact ⟨Basis.toMatrix_mul_toMatrix_flip _ _,Basis.toMatrix_mul_toMatrix_flip _ _⟩

variable {p : ℕ} [Fact p.Prime] [Module (PadicAlgCl p) X] [Module (PadicAlgCl p) Y]
    (a : ℕ → Basis I (PadicAlgCl p) X) (b : ℕ → Basis J (PadicAlgCl p) Y)
    (e : Y ≃ₗ[PadicAlgCl p] Dual (PadicAlgCl p) X)
    (N : ℕ) (hN : N ≠ 0)

local notation "k" => PadicAlgCl p
local notation "K" => Local p

variable (hd : ∀ᶠ n in atTop, ∀ i j, e (b n j) (a n i) ∈ integers p)
    (hi : ∀ᶠ n in atTop, ∀ i j, (N : PadicAlgCl p)^2 *
      (b n).repr (e.symm ((a n).coord i)) j ∈ integers p)

def traces (hd : ∀ᶠ n in atTop, ∀ i j, e (b n j) (a n i) ∈ integers p)
    (hi : ∀ᶠ n in atTop, ∀ i j, (N : k)^2 *
      (b n).repr (e.symm ((a n).coord i)) j ∈ integers p) :
    PairSequence p N I J where
  P n := Matrix.of fun i j => e (b n j) (a n i)
  Q n := Matrix.of fun j i => (b n).repr (e.symm ((a n).coord i)) j
  inverse := Eventually.of_forall fun n => trace_matrices (a n) (b n) e
  direct i j := hd.mono fun _ h => h i j
  scaled j i := hi.mono fun _ h => h i j

include hN hd hi in
theorem gap {V W : Type} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (A : Basis I K V) (B : Basis J K W) (E : W ≃ₗ[K] Dual K V)
    (h : ∀ i j, Lim (fun n => e (b n j) (a n i)) (E (B j) (A i))) :
    PairingGap (ν p) (coordNorm (ν p) A) (coordNorm (ν p) B) E (ν p ((N : K)^2)) := by
  rw [pow_two,AddValuation.map_mul]
  exact (traces a b e N hd hi).gap_for_trace hN A B E (fun i j => (h i j).choose_spec.symm)

end LeanK6.Tower
