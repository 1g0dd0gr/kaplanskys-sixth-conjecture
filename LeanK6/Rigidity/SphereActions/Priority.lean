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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

/-! §4.1. The combinatorics of the root charts. Near a stable sphere whose
clusters are intervals, the gaps between consecutive marks are ordered by
size. In every interval one gap is the largest, and the ratio of a gap to
the largest one is a product of ratios of neighbours in the tree of
maxima. -/
noncomputable section
namespace LeanK6.PeriodMaps.Spheres
open Finset

section Tree
variable {N : ℕ} (p : Fin N → ℕ)

/-- The gap c is the largest one between c and a. -/
def Above (c a : Fin N) : Prop :=
  ∀ k : Fin N, (c ≤ k ∧ k ≤ a) ∨ (a ≤ k ∧ k ≤ c) → p k ≤ p c

theorem Above.refl (a : Fin N) : Above p a a := by
  intro k hk
  have : k = a := by
    rcases hk with h | h
    · exact le_antisymm h.2 h.1
    · exact le_antisymm h.2 h.1
  rw [this]

variable {p}

theorem Above.le {c a : Fin N} (h : Above p c a) : p a ≤ p c :=
  h a (by rcases le_total c a with h | h <;> simp [h])

theorem Above.trans {c b a : Fin N} (h : Above p c b) (h' : Above p b a) : Above p c a := by
  intro k hk
  have : ((c ≤ k ∧ k ≤ b) ∨ (b ≤ k ∧ k ≤ c)) ∨ ((b ≤ k ∧ k ≤ a) ∨ (a ≤ k ∧ k ≤ b)) := by
    simp only [Fin.le_def] at hk ⊢
    omega
  rcases this with e | e
  · exact h k e
  · exact (h' k e).trans h.le

/-- Two gaps above the same one are comparable. -/
theorem Above.descend {c b a : Fin N} (h : Above p c a) (h' : Above p b a) (hc : p b ≤ p c) :
    Above p c b := by
  intro k hk
  have : ((c ≤ k ∧ k ≤ a) ∨ (a ≤ k ∧ k ≤ c)) ∨ ((b ≤ k ∧ k ≤ a) ∨ (a ≤ k ∧ k ≤ b)) := by
    simp only [Fin.le_def] at hk ⊢
    omega
  rcases this with e | e
  · exact h k e
  · exact (h' k e).trans hc

variable (p) in
open Classical in
/-- The product of the ratios on the way from a up to b. -/
def climb {R : Type*} [CommMonoid R] (t : Fin N → R) (b a : Fin N) : R :=
  ∏ c ∈ univ.filter (fun c => Above p c a ∧ p c < p b), t c

variable {R : Type*} [CommMonoid R] (t : Fin N → R)

theorem climb_self (a : Fin N) : climb p t a a = 1 := by
  classical
  rw [climb,filter_eq_empty_iff.mpr,prod_empty]
  rintro c - ⟨h,h'⟩
  exact h'.not_ge h.le

theorem climb_mul {d b a : Fin N} (h : Above p b a) (hd : p b ≤ p d) :
    climb p t d a = climb p t d b * climb p t b a := by
  classical
  rw [climb,climb,climb,← prod_union]
  · refine prod_congr (Finset.ext fun c => ?_) fun _ _ => rfl
    simp only [mem_filter,mem_univ,true_and,mem_union]
    constructor
    · rintro ⟨h₁,h₂⟩
      rcases lt_or_ge (p c) (p b) with e | e
      · exact .inr ⟨h₁,e⟩
      · exact .inl ⟨h₁.descend h e,h₂⟩
    · rintro (⟨h₁,h₂⟩ | ⟨h₁,h₂⟩)
      · exact ⟨h₁.trans h,h₂⟩
      · exact ⟨h₁,h₂.trans_le hd⟩
  · rw [disjoint_filter]
    rintro c - ⟨h₁,_⟩ ⟨_,h₂⟩
    exact h₂.not_ge h₁.le

variable (p) in
/-- The next larger gap. -/
def Next (b a : Fin N) : Prop :=
  b ≠ a ∧ Above p b a ∧ ∀ c, Above p c a → c ≠ a → p b ≤ p c

theorem exists_next {o a : Fin N} (ho : ∀ k, p k ≤ p o) (ha : a ≠ o) : ∃ b, Next p b a := by
  classical
  obtain ⟨b,hb,hm⟩ := exists_min_image (univ.filter fun c => Above p c a ∧ c ≠ a) p
    ⟨o,mem_filter.mpr ⟨mem_univ _,fun k _ => ho k,ha.symm⟩⟩
  rw [mem_filter] at hb
  exact ⟨b,hb.2.2,hb.2.1,fun c h h' => hm c (mem_filter.mpr ⟨mem_univ _,h,h'⟩)⟩

theorem climb_next (hp : Function.Injective p) {b a : Fin N} (h : Next p b a) :
    climb p t b a = t a := by
  classical
  rw [climb]
  have e : univ.filter (fun c => Above p c a ∧ p c < p b) = {a} := by
    ext c
    simp only [mem_filter,mem_univ,true_and,mem_singleton]
    constructor
    · rintro ⟨h₁,h₂⟩
      by_contra hc
      exact h₂.not_ge (h.2.2 c h₁ hc)
    · rintro rfl
      exact ⟨Above.refl p c,lt_of_le_of_ne h.2.1.le fun e => h.1 (hp e).symm⟩
  rw [e,prod_singleton]

end Tree

/-- The products of the ratios of neighbours are the ratios of the gaps. -/
theorem climb_ratio {N : ℕ} {p : Fin N → ℕ} (hp : Function.Injective p) {F : Type*} [Field F]
    {g t : Fin N → F} (hg : ∀ a, g a ≠ 0) (ht : ∀ b a, Next p b a → t a = g a / g b)
    {b a : Fin N} (h : Above p b a) : climb p t b a = g a / g b := by
  induction hd : p b - p a using Nat.strong_induction_on generalizing a with
  | _ d ih =>
  subst hd
  by_cases e : b = a
  · subst e
    rw [climb_self,div_self (hg b)]
  classical
  obtain ⟨c,hc,hm⟩ := exists_min_image (univ.filter fun c => Above p c a ∧ c ≠ a) p
    ⟨b,mem_filter.mpr ⟨mem_univ _,h,e⟩⟩
  rw [mem_filter] at hc
  have hn : Next p c a :=
    ⟨hc.2.2,hc.2.1,fun d h h' => hm d (mem_filter.mpr ⟨mem_univ _,h,h'⟩)⟩
  have cb : p c ≤ p b := hn.2.2 b h e
  have ac : p a < p c := lt_of_le_of_ne hn.2.1.le fun e => hn.1 (hp e).symm
  rw [climb_mul t hn.2.1 cb,climb_next t hp hn,ht c a hn,
    ih (p b - p c) (by omega) (h.descend hn.2.1 cb) rfl]
  field_simp [hg a,hg b,hg c]

section Intervals
variable {n : ℕ}

/-- The gaps between two marks. -/
def gaps (i j : Fin (n+2)) : Finset (Fin (n+1)) :=
  univ.filter fun k => i.val ≤ k.val ∧ k.val < j.val

theorem mem_gaps {i j : Fin (n+2)} {k : Fin (n+1)} :
    k ∈ gaps i j ↔ i.val ≤ k.val ∧ k.val < j.val := by simp [gaps]

theorem gaps_nonempty {i j : Fin (n+2)} (h : i < j) : (gaps i j).Nonempty :=
  ⟨⟨i.val,by have := j.isLt; have : i.val < j.val := h; omega⟩,mem_gaps.mpr ⟨le_rfl,h⟩⟩

variable (p : Fin (n+1) → ℕ)

/-- The largest gap between two marks. -/
def top (i j : Fin (n+2)) : Fin (n+1) :=
  if h : i < j then (exists_max_image (gaps i j) p (gaps_nonempty h)).choose else 0

variable {i j : Fin (n+2)} (h : i < j)
include h

theorem top_mem : top p i j ∈ gaps i j := by
  rw [top,dite_eq_left h]
  exact (exists_max_image (gaps i j) p (gaps_nonempty h)).choose_spec.1

theorem le_top {k : Fin (n+1)} (hk : k ∈ gaps i j) : p k ≤ p (top p i j) := by
  rw [top,dite_eq_left h]
  exact (exists_max_image (gaps i j) p (gaps_nonempty h)).choose_spec.2 k hk

theorem top_above {k : Fin (n+1)} (hk : k ∈ gaps i j) : Above p (top p i j) k := by
  intro l hl
  apply le_top p h
  have a := mem_gaps.mp (top_mem p h)
  have b := mem_gaps.mp hk
  rw [mem_gaps]
  simp only [Fin.le_def] at hl
  omega

variable {p}

theorem top_eq (hp : Function.Injective p) {k : Fin (n+1)} (hk : k ∈ gaps i j)
    (hm : ∀ l ∈ gaps i j, p l ≤ p k) : top p i j = k :=
  hp (le_antisymm (hm _ (top_mem p h)) (le_top p h hk))

end Intervals

end LeanK6.PeriodMaps.Spheres
end
