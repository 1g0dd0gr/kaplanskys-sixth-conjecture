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

public import LeanK6.ColoredSpheres.RibbonOperators.Finite

@[expose] public section

/-! Generators for the ordered disk in §4.5. A chord rotates the
two endpoints together along an arc on one side of the row of points.
The proof uses the Artin relations to check stability under every half
twist. This gives ordinary generation from the normal presentation. -/

noncomputable section
namespace LeanK6.ColoredSpheres.Braid.DiskBraids

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

namespace Chords

variable {G : Type*} [Group G]

def turn (a : G) : G →* G where
  toFun x := a*x*a⁻¹
  map_one' := by simp
  map_mul' x y := by simp only [mul_assoc, inv_mul_cancel_left]

theorem turn_mul (a b x : G) : turn (a*b) x = turn a (turn b x) := by
  change a*b*x*(a*b)⁻¹ = a*(b*x*b⁻¹)*a⁻¹
  rw [mul_inv_rev]
  simp only [mul_assoc]

@[simp] theorem turn_one (x : G) : turn 1 x = x := by
  change 1*x*1⁻¹ = x
  simp

theorem turn_comm {a b : G} (e : a*b = b*a) : turn a b = b := by
  change a*b*a⁻¹ = b
  rw [e, mul_inv_cancel_right]

theorem turn_swap {a b : G} (e : a*b = b*a) (x : G) :
    turn a (turn b x) = turn b (turn a x) := by
  rw [← turn_mul, e, turn_mul]

theorem turn_back {a b c : G} (e : turn a b = c) : turn a⁻¹ c = b := by
  rw [← e, ← turn_mul, inv_mul_cancel, turn_one]

theorem turn_mem {a x : G} {M : Subgroup G} (sq : a ^ 2 ∈ M)
    (back : turn a⁻¹ x ∈ M) : turn a x ∈ M := by
  have h : turn (a^2) (turn a⁻¹ x) ∈ M := M.mul_mem (M.mul_mem sq back) (M.inv_mem sq)
  rwa [← turn_mul, pow_two, mul_inv_cancel_right] at h

variable (m : ℕ)

/-- The endpoints are numbered i and i+t+1, with t intervening points. -/
def chord (i : ℕ) : ℕ → Disk m
  | 0 => gen m i ^ 2
  | t+1 => turn (gen m (i+t+1)) (chord i t)

theorem chord_mem (i t : ℕ) : chord m i t ∈ ordered m := by
  induction t with
  | zero => exact gen_sq i
  | succ t ih =>
    rw [chord]
    exact (orderedNormal (m:=m)).conj_mem _ ih _

theorem chord_earlier (i t k : ℕ) (h : k+1 < i) :
    turn (gen m k) (chord m i t) = chord m i t := by
  induction t with
  | zero => rw [chord, map_pow, turn_comm ((relations m).far k i h)]
  | succ t ih =>
    rw [chord, turn_swap ((relations m).far k (i+t+1) (by omega)), ih]

theorem chord_later (i t k : ℕ) (h : i+t+1 < k) :
    turn (gen m k) (chord m i t) = chord m i t := by
  induction t with
  | zero => rw [chord, map_pow, turn_comm ((relations m).far i k h).symm]
  | succ t ih =>
    rw [chord, turn_swap ((relations m).far (i+t+1) k (by omega)).symm, ih (by omega)]

/-- Sliding the initial endpoint by one step. -/
theorem chord_slide (i t : ℕ) (h : i+t+2 < m) :
    turn (gen m i) (chord m i (t+1)) = chord m (i+1) t := by
  induction t with
  | zero =>
    have b : turn (gen m i * gen m (i+1)) (gen m i) = gen m (i+1) := by
      change gen m i * gen m (i+1) * gen m i * (gen m i * gen m (i+1))⁻¹ = _
      rw [(relations m).three i (by omega), mul_assoc (gen m (i+1)),
        mul_inv_cancel_right]
    rw [chord, chord, chord, ← turn_mul, map_pow, b]
  | succ t ih =>
    have e : chord m (i+1) (t+1) = turn (gen m (i+1+t+1)) (chord m (i+1) t) := rfl
    rw [chord, turn_swap ((relations m).far i (i+(t+1)+1) (by omega)), ih (by omega), e,
      show i+(t+1)+1 = i+1+t+1 by omega]

/-- A half twist with both endpoints strictly inside the chord commutes
with the chord even though their descriptions use common generators. -/
theorem chord_inside (i t k : ℕ) (hi : i < k) (hk : k < i+t)
    (h : i+t+1 < m) : turn (gen m k) (chord m i t) = chord m i t := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases ht : k < i+t
    · rw [chord, turn_swap ((relations m).far k (i+t+1) (by omega)), ih ht (by omega)]
    have e : k = i+t := by omega
    subst k
    cases t with
    | zero => omega
    | succ t =>
      rw [chord, chord, ← turn_mul, ← turn_mul, show i+(t+1) = i+t+1 by omega,
        (relations m).three (i+t+1) (by omega), turn_mul, turn_mul,
        chord_later m i t (i+t+1+1) (by omega)]

def arcs : Set (Disk m) := {x | ∃ i t : ℕ, i+t+1 < m ∧ x = chord m i t}

def subgroup := Subgroup.closure (arcs m)

theorem includes (i t : ℕ) (h : i+t+1 < m) : chord m i t ∈ subgroup m :=
  Subgroup.subset_closure (show _ ∈ arcs m from ⟨i,t,h,rfl⟩)

theorem square (k : ℕ) : gen m k ^ 2 ∈ subgroup m := by
  by_cases h : k+1 < m
  · exact includes m k 0 h
  · rw [(relations m).small k (by omega), one_pow]
    exact (subgroup m).one_mem

theorem shifted (i t k : ℕ) (h : i+t+1 < m) :
    turn (gen m k) (chord m i t) ∈ subgroup m := by
  by_cases e : m ≤ k+1
  · rw [(relations m).small _ e, turn_one]
    exact includes m i t h
  by_cases h₁ : k+1 < i
  · rw [chord_earlier m i t k h₁]
    exact includes m i t h
  by_cases h₂ : i+t+1 < k
  · rw [chord_later m i t k h₂]
    exact includes m i t h
  by_cases h₃ : i = k+1
  · subst i
    apply turn_mem (square m k)
    rw [turn_back (chord_slide m k t (by omega))]
    exact includes m k (t+1) (by omega)
  by_cases h₄ : k = i+t+1
  · subst k
    exact includes m i (t+1) (by omega)
  by_cases h₅ : k = i
  · subst k
    cases t with
    | zero => rw [chord, map_pow, turn_comm (rfl : gen m i * gen m i = _)]; exact square m i
    | succ t =>
      rw [chord_slide m i t (by omega)]
      exact includes m (i+1) t (by omega)
  by_cases h₆ : k = i+t
  · subst k
    cases t with
    | zero => omega
    | succ t =>
      apply turn_mem (square m (i+t+1))
      rw [chord, ← turn_mul, inv_mul_cancel, turn_one]
      exact includes m i t (by omega)
  rw [chord_inside m i t k (by omega) (by omega) h]
  exact includes m i t h

def preserves (g : Disk m) := subgroup m ≤ (subgroup m).comap (turn g)

theorem gen_preserves (k : ℕ) : preserves m (gen m k) := by
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨i,t,h,rfl⟩
  exact shifted m i t k h

theorem mul_preserves (g h : Disk m) (hg : preserves m g) (hh : preserves m h) :
    preserves m (g*h) := by
  intro x hx
  change turn (g*h) x ∈ subgroup m
  rw [turn_mul]
  exact hg (hh hx)

theorem all_preserve (g : Disk m) : preserves m g ∧ preserves m g⁻¹ := by
  induction g using disk_induction m with
  | one =>
    have o : preserves m 1 := by
      intro x hx
      change turn 1 x ∈ subgroup m
      rwa [turn_one]
    rw [inv_one]
    exact ⟨o,o⟩
  | atom k =>
    refine ⟨gen_preserves m k,?_⟩
    intro x hx
    change turn (gen m k)⁻¹ x ∈ subgroup m
    apply turn_mem
    · rw [inv_pow]
      exact (subgroup m).inv_mem (square m k)
    · rw [inv_inv]
      exact gen_preserves m k hx
  | inv g ih =>
    rw [inv_inv]
    exact ih.symm
  | mul g h hg hh =>
    rw [mul_inv_rev]
    exact ⟨mul_preserves m _ _ hg.1 hh.1, mul_preserves m _ _ hh.2 hg.2⟩

theorem ordinary_generation : Subgroup.closure (arcs m) = ordered m := by
  refine le_antisymm ((Subgroup.closure_le _).mpr ?_) ?_
  · rintro _ ⟨i,t,_,rfl⟩
    exact chord_mem m i t
  · haveI : (subgroup m).Normal := ⟨fun _ h g => (all_preserve m g).1 h⟩
    change Subgroup.normalClosure (squares m) ≤ subgroup m
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨i,rfl⟩
    exact square m i

end Chords
end LeanK6.ColoredSpheres.Braid.DiskBraids
