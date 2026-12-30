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
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! # Matching scalar blocks on the two sides of a limit -/
@[expose] public section
noncomputable section
namespace LeanK6.Tree
open LeanK6.GroundField LeanK6.Ultra LeanK6.Tower Matrix
open scoped Kronecker
set_option maxHeartbeats 125000

variable {p : ℕ} [Fact p.Prime] {A B C D I : Type}
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
local notation "k" => PadicAlgCl p
local notation "K" => Local p

def Block (f : ℕ → Matrix A A k) (g : Matrix B B K) : Prop :=
  ∃ x y, Lim (p := p) x y ∧ (∀ n, f n = x n • 1) ∧ g = y • 1

namespace Block
variable {f : ℕ → Matrix A A (PadicAlgCl p)} {g : Matrix B B (Local p)}
    {r : ℕ → Matrix C C (PadicAlgCl p)} {s : Matrix D D (Local p)}

theorem of_eq {x : ℕ → k} {y : K} (h : Lim x y)
    (hf : ∀ n, f n = x n • 1) (hg : g = y • 1) : Block f g :=
  ⟨x,y,h,hf,hg⟩

theorem congr {f' : ℕ → Matrix A A k} {g' : Matrix B B K} (h : Block f g)
    (hf : ∀ n, f n = f' n) (hg : g = g') : Block f' g' := by
  rwa [← funext hf,← hg]

theorem zero (hf : ∀ n, f n = 0) (hg : g = 0) : Block f g :=
  of_eq Lim.zero (fun n => by rw [hf,zero_smul]) (by rw [hg,zero_smul])

theorem one (hf : ∀ n, f n = 1) (hg : g = 1) : Block f g :=
  of_eq Lim.one (fun n => by rw [hf,one_smul]) (by rw [hg,one_smul])

theorem delta (P : Prop) [Decidable P] (hf : ∀ n, f n = if P then 1 else 0)
    (hg : g = if P then 1 else 0) : Block f g := by
  split at hg
  · exact one (fun n => (hf n).trans (if_pos ‹P›)) hg
  · exact zero (fun n => (hf n).trans (if_neg ‹¬ P›)) hg

theorem mul [Fintype A] [Fintype B] {f' : ℕ → Matrix A A k} {g' : Matrix B B K}
    (h : Block f g) (h' : Block f' g') : Block (fun n => f n * f' n) (g * g') := by
  obtain ⟨x,y,hx,hf,hg⟩ := h
  obtain ⟨z,w,hz,hf',hg'⟩ := h'
  exact of_eq (hx.mul hz)
    (fun n => by rw [hf,hf',Matrix.smul_mul,Matrix.one_mul,smul_smul])
    (by rw [hg,hg',Matrix.smul_mul,Matrix.one_mul,smul_smul])

theorem tensor (h : Block f g) (h' : Block r s) :
    Block (fun n => f n ⊗ₖ r n) (g ⊗ₖ s) := by
  obtain ⟨x,y,hx,hf,hg⟩ := h
  obtain ⟨z,w,hz,hr,hs⟩ := h'
  exact of_eq (hx.mul hz)
    (fun n => by rw [hf,hr,smul_kronecker,kronecker_smul,one_kronecker_one,smul_smul])
    (by rw [hg,hs,smul_kronecker,kronecker_smul,one_kronecker_one,smul_smul])

theorem sandwich [Fintype A] [Fintype B] (h : Block f g)
    (u : ℕ → Matrix A C k) (v : ℕ → Matrix C A k) (u' : Matrix B D K) (v' : Matrix D B K)
    (hvu : Block (fun n => v n * u n) (v' * u')) :
    Block (fun n => v n * (f n * u n)) (v' * (g * u')) := by
  obtain ⟨x,y,hx,hf,hg⟩ := h
  obtain ⟨z,w,hz,hr,hs⟩ := hvu
  change ∀ n, v n * u n = z n • 1 at hr
  exact of_eq (hx.mul hz)
    (fun n => by rw [hf,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,hr,smul_smul])
    (by rw [hg,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,hs,smul_smul])

theorem sum [Fintype I] {f : ℕ → I → Matrix A A k} {g : I → Matrix B B K}
    (h : ∀ i, Block (fun n => f n i) (g i)) :
    Block (fun n => ∑ i, f n i) (∑ i, g i) := by
  choose x y hl hf hg using h
  refine of_eq (Lim.sum (z := fun n i => x i n) (r := y) hl) ?_ ?_
  · intro n
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ => hf i n
  · rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ => hg i

theorem coeff (a : A) (b : B) (h : Block f g) :
    Lim (fun n => f n a a) (g b b) := by
  obtain ⟨x,y,hx,hf,hg⟩ := h
  simpa only [hf,hg,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one] using hx

end Block
end LeanK6.Tree
