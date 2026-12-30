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

public import LeanK6.Divisibility.TensorPowers.TraceLimit
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Slopes of almost additive real sequences, §6.1

Use the finite limit from the opposite trace test and superadditivity.
At a fixed length, pass to the subsequence of multiples. The two-sided
defect then bounds the difference from the linear function of that length.
This estimate applies simultaneously to all lengths in the mixed expansion.
-/

noncomputable section
namespace LeanK6.Power
open Filter Topology

variable {u v w : ℕ → ℝ} {s t r c d C D : ℝ}

/-- Finite defect of additivity, including the empty word. -/
def Defect (u : ℕ → ℝ) (C : ℝ) : Prop :=
  ∀ m n, |u (m+n) - (u m + u n)| ≤ C

/-- A slope with an error independent of the length. -/
def Tracks (u : ℕ → ℝ) (s C : ℝ) : Prop :=
  ∀ n, |u n - (n:ℝ) * s| ≤ C

/-- The tensor-power limit and its convergence on nonzero maps. -/
def slope (u : ℕ → ℝ) (_C : ℝ) : ℝ := limUnder atTop (fun n : ℕ => u n / n)

/-- A nonzero trace against an opposite map supplies a finite comparison
sequence. Its own tensor costs need only satisfy the lower estimate. -/
def PairedPowers (u : ℕ → ℝ) (C : ℝ) : Prop :=
  ∃ (v : ℕ → ℝ) (t : ℝ), LowerPowers v C ∧ ∀ n : ℕ, u n + v n ≤ n * t + C

theorem LowerPowers.converges (hu : LowerPowers u C) (hp : PairedPowers u C) :
    Tendsto (fun n : ℕ => u n / n) atTop (𝓝 (slope u C)) := by
  obtain ⟨v,t,hv,ht⟩ := hp
  obtain ⟨a,ha,_⟩ := hu.finite_limit hv ht
  unfold slope
  rw [ha.limUnder_eq]
  exact ha

/-- On the subsequence of lengths divisible by m the limiting cost
per block is m times the original limiting cost. -/
theorem block_limit (hu : Tendsto (fun n : ℕ => u n / n) atTop (𝓝 s))
    {m : ℕ} (hm : 0 < m) :
    Tendsto (fun k : ℕ => u (m*k) / k) atTop (𝓝 ((m:ℝ)*s)) := by
  have hm' : Tendsto (fun k => m*k) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop b] with k hk
    exact hk.trans (Nat.le_mul_of_pos_left k hm)
  apply ((hu.comp hm').const_mul (m:ℝ)).congr
  intro k
  dsimp
  have hm₀ : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [Nat.cast_mul, ← div_div, ← mul_div_assoc, mul_div_cancel₀ _ hm₀]

theorem Defect.nonneg (h : Defect u C) : 0 ≤ C :=
  (abs_nonneg _).trans (h 0 0)

theorem Defect.zero (h : Defect u C) : |u 0| ≤ C := by
  have he : u (0+0) - (u 0 + u 0) = -u 0 := by rw [zero_add]; ring
  simpa only [he,abs_neg] using h 0 0

/-- The cost of forming n identical blocks is exactly n−1 defect bounds. -/
theorem Defect.blocks (h : Defect u C) (m n : ℕ) (hn : 0 < n) :
    (n:ℝ) * (u m - C) + C ≤ u (m*n) ∧ u (m*n) ≤ (n:ℝ) * (u m+C) - C := by
  induction n with
  | zero => exact (lt_irrefl _ hn).elim
  | succ n ih =>
    cases n with
    | zero => simp
    | succ n =>
      obtain ⟨L,H⟩ := ih (Nat.succ_pos _)
      obtain ⟨l,h'⟩ := abs_le.mp (h (m*n.succ) m)
      rw [Nat.mul_succ m n.succ,Nat.cast_succ n.succ]
      constructor <;> linarith

/-- Applying the rough tensor-product bound at the multiples of a
fixed length and dividing by the number of blocks gives a uniform error. -/
theorem Defect.tracks (h : Defect u C)
    (hu : Tendsto (fun n : ℕ => u n / n) atTop (𝓝 s)) : Tracks u s C := by
  intro m
  rcases m.eq_zero_or_pos with rfl | hm
  · simpa only [Nat.cast_zero,zero_mul,sub_zero] using h.zero
  have hl := block_limit hu hm
  have l : u m - C ≤ (m:ℝ)*s := by
    apply ge_of_tendsto hl
    filter_upwards [eventually_gt_atTop (0:ℕ)] with k hk
    rw [le_div_iff₀ (Nat.cast_pos.mpr hk : (0:ℝ) < k)]
    linarith only [(h.blocks m k hk).1,h.nonneg]
  have r : (m:ℝ)*s ≤ u m + C := by
    apply le_of_tendsto hl
    filter_upwards [eventually_gt_atTop (0:ℕ)] with k hk
    rw [div_le_iff₀ (Nat.cast_pos.mpr hk : (0:ℝ) < k)]
    linarith only [(h.blocks m k hk).2,h.nonneg]
  exact abs_le.mpr (by constructor <;> linarith)

theorem Tracks.limit (h : Tracks u s C) :
    Tendsto (fun n : ℕ => u n / n) atTop (𝓝 s) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_gt_atTop (0:ℕ),
    (tendsto_const_div_atTop_nhds_zero_nat C).eventually (gt_mem_nhds hε)] with n hn he
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  rw [Real.dist_eq, ← mul_div_cancel_left₀ s hp.ne', ← sub_div, abs_div,abs_of_pos hp]
  exact (div_le_div_of_nonneg_right (h n) hp.le).trans_lt he

theorem Tracks.unique (hu : Tracks u s C) (hv : Tracks u t D) : s = t :=
  tendsto_nhds_unique hu.limit hv.limit

theorem Tracks.one (h : Tracks u s C) : |u 1 - s| ≤ C := by
  simpa only [Nat.cast_one,one_mul] using h 1

/-- Any fixed additive cost disappears. -/
theorem erase (h : ∀ n : ℕ, (n:ℝ) * s ≤ n*t + C) : s ≤ t := by
  by_contra! h'
  have hs := sub_pos.mpr h'
  obtain ⟨n,hn⟩ := exists_nat_gt (C / (s-t))
  have he := (div_lt_iff₀ hs).mp hn
  linarith [h n]

theorem Tracks.le (hu : Tracks u s c) (hv : Tracks v t d)
    (h : ∀ n, u n ≤ v n + C) : s ≤ t := by
  apply erase (C := c+d+C)
  intro n
  linarith [(abs_le.mp (hu n)).1,(abs_le.mp (hv n)).2,h n]

theorem Tracks.shift (hu : Tracks u s c) (a : ℝ) :
    Tracks (fun n => (n:ℝ) * a + u n) (a+s) c := by
  intro n
  rw [mul_add,add_sub_add_left_eq_sub]
  exact hu n

theorem Tracks.plus (hu : Tracks u s c) (hv : Tracks v t d) :
    Tracks (fun n => u n + v n) (s+t) (c+d) := by
  intro n
  rw [mul_add,add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add (hu n) (hv n))

theorem Tracks.repeat_block (hu : Tracks u s c) (m : ℕ) :
    Tracks (fun n => u (m*n)) ((m:ℝ)*s) c := by
  intro n
  have h := hu (m*n)
  rwa [Nat.cast_mul,mul_comm (m:ℝ),mul_assoc] at h

theorem Tracks.near (hu : Tracks u s c) (hv : Tracks v t d)
    (h : ∀ n, |u n - v n| ≤ C) : s = t := by
  apply le_antisymm
  · exact hu.le hv (C := C) fun n => by linarith [(abs_le.mp (h n)).2]
  exact hv.le hu (C := C) fun n => by linarith [(abs_le.mp (h n)).1]

theorem Tracks.product (hu : Tracks u s c) (hv : Tracks v t d) (hw : Tracks w r D)
    (h : ∀ n, |w n - (u n + v n)| ≤ C) : r = s+t :=
  hw.near (hu.plus hv) h

theorem Tracks.add_bound (hu : Tracks u s c) (hv : Tracks v t d) (hw : Tracks w r D)
    (h : ∀ n, u n + v n ≤ w n + C) : s+t ≤ r :=
  (hu.plus hv).le hw h

theorem Tracks.trace (hu : Tracks u s c) (hv : Tracks v t d)
    (h : ∀ n, u n + v n ≤ (n:ℝ)*r + C) : s+t ≤ r := by
  apply erase (C := c+d+C)
  intro n
  have h₀ := (abs_le.mp ((hu.plus hv) n)).1
  linarith [h n]

theorem Tracks.lower (hu : Tracks u s c) (h : ∀ n : ℕ, (n:ℝ)*r ≤ u n + C) : r ≤ s := by
  apply erase (C := c+C)
  intro n
  linarith [(abs_le.mp (hu n)).2,h n]

theorem Tracks.bound (hu : Tracks u s c) (h : ∀ n, u n ≤ (n:ℝ)*r + C) : s ≤ r := by
  apply erase (C := c+C)
  intro n
  linarith [(abs_le.mp (hu n)).1,h n]

theorem Tracks.min_block (hu : Tracks u s c) (hv : Tracks v t d)
    (j k : ℕ) :
    ((j+k:ℕ):ℝ) * min s t ≤ (u j + v k) + (c+d) := by
  rw [Nat.cast_add,add_mul]
  have h₁ := mul_le_mul_of_nonneg_left (min_le_left s t) (Nat.cast_nonneg (α := ℝ) j)
  have h₂ := mul_le_mul_of_nonneg_left (min_le_right s t) (Nat.cast_nonneg (α := ℝ) k)
  linarith [(abs_le.mp (hu j)).1,(abs_le.mp (hv k)).1]

/-- The two block sizes may vary with n. The ultrametric estimate applies to the full
mixed-word expansion. -/
theorem Tracks.ultra (hu : Tracks u s c) (hv : Tracks v t d) (hw : Tracks w r D)
    (h : ∀ n, ∃ j k, j+k=n ∧ u j + v k ≤ w n + C) : min s t ≤ r := by
  apply hw.lower (C := C+c+d)
  intro n
  obtain ⟨j,k,rfl,hjk⟩ := h n
  linarith [hu.min_block hv j k,hjk]

/-- Coarse multiplicativity without appeal to a limit. Dual upper and
lower errors at the three word types give the uniform factor four. -/
theorem four_cost {x y z dx dy dz : ℝ} (hc : 0 ≤ C)
    (lower : x+y ≤ z + C) (upper : z ≤ dz+C)
    (pure : dz ≤ dx+dy+C) (hx : dx ≤ x+C) (hy : dy ≤ y+C) :
    |z-(x+y)| ≤ 4*C := by
  rw [abs_le]
  constructor <;> linarith

end LeanK6.Power
