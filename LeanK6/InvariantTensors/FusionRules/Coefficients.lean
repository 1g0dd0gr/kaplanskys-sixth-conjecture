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

public import LeanK6.InvariantTensors.FusionRules.Trivalent

/-! # Matrix coefficients in two different trees -/
@[expose] public section
noncomputable section
namespace LeanK6.Fusion

open Matrix
variable {I J V W k : Type*} [Field k] [Fintype V] [DecidableEq V]
    [Fintype W] [Fintype J]

theorem transfer (L : I → Matrix W V k) (Q : I → Matrix V W k)
    (R : J → Matrix W V k) (M : Matrix J I k) (N : Matrix I J k)
    (hL : ∀ i, L i = ∑ j, M j i • R j)
    (hQ : ∀ i j, Q i * R j = N i j • 1)
    (Y : Matrix W W k) (D : Matrix J J k)
    (hY : ∀ j, Y * R j = ∑ l, D l j • R l) (i j : I) :
    Q i * Y * L j = (N * D * M) i j • 1 := by
  rw [hL]
  simp only [Matrix.mul_sum,Matrix.mul_smul,Matrix.mul_assoc,hY,hQ,Matrix.mul_apply,
    Finset.sum_smul,Finset.sum_mul,Finset.smul_sum,smul_smul]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  congr 1
  ring

theorem inverse_coefficients [Nonempty V] (L : I → Matrix W V k) (Q : I → Matrix V W k)
    (R : J → Matrix W V k) (M : Matrix J I k) (N : Matrix I J k)
    [DecidableEq I] (hL : ∀ i, L i = ∑ j, M j i • R j)
    (hQ : ∀ i j, Q i * R j = N i j • 1)
    (h : ∀ i j, Q i * L j = if i = j then 1 else 0) : N * M = 1 := by
  classical
  ext i j
  let v := Classical.arbitrary V
  have he := h i j
  rw [hL,Matrix.mul_sum] at he
  simp only [Matrix.mul_smul,hQ,smul_smul] at he
  have hv := congrArg (fun A => A v v) he
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply_eq,mul_one] at hv
  rw [Matrix.mul_apply,Matrix.one_apply]
  simp_rw [mul_comm (N i _)]
  rw [hv]
  split <;> simp

/-- Completeness of the inner simple decomposition removes a closed
loop. This form also holds when some summands have multiplicity zero. -/
theorem weighted_trace {S : Type*} [Fintype S] {A : S → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] {n : S → ℕ} [DecidableEq W]
    (U : ∀ i, Fin (n i) → Matrix W (A i) k)
    (P : ∀ i, Fin (n i) → Matrix (A i) W k)
    (h : ∑ i, ∑ j, U i j * P i j = 1)
    (T : Matrix W W k) (c : ∀ i, Fin (n i) → k)
    (hc : ∀ i j, P i j * T * U i j = c i j • 1) :
    (∑ i, (Fintype.card (A i) : k) * ∑ j, c i j) = T.trace := by
  calc
    _ = ∑ i, ∑ j, trace (T * (U i j * P i j)) := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [← Matrix.mul_assoc,trace_mul_cycle,hc,trace_smul,trace_one,smul_eq_mul,mul_comm]
    _ = trace (T * ∑ i, ∑ j, U i j * P i j) := by
      simp only [Matrix.mul_sum,trace_sum]
    _ = _ := by rw [h,Matrix.mul_one]

end LeanK6.Fusion
