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

public import LeanK6.InvariantTensors.Contractions.Bicommutant
public import Mathlib.GroupTheory.Perm.Sign

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Straightening: order and large decreasing subsequences -/
noncomputable section
set_option maxHeartbeats 650000
namespace LeanK6.IntegralTensors
namespace Permutation
open Equiv
variable {k d : ℕ} {σ τ π : Perm (Fin k)}

theorem decreasing {i : Fin k} {m : ℕ} (h : Ends σ i m) :
    ∃ s : Finset (Fin k), s.card = m+1 ∧ i ∈ s ∧
      (∀ a ∈ s, a ≤ i) ∧ ∀ a ∈ s, ∀ b ∈ s, a < b → σ b < σ a := by
  induction h with
  | one i => exact ⟨{i},by simp,by simp,by simp,by simp⟩
  | @step i j m hi hij he ih =>
    obtain ⟨s,hc,hi',hu,hd⟩ := ih
    have hnot : j ∉ s := fun hj => hij.not_ge (hu _ hj)
    refine ⟨insert j s,by rw [Finset.card_insert_of_notMem hnot,hc],Finset.mem_insert_self _ _,
      ?_,?_⟩
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl | h
      · exact le_rfl
      exact (hu a h).trans hij.le
    intro a ha b hb hab
    rcases Finset.mem_insert.mp ha with rfl | h
    · rcases Finset.mem_insert.mp hb with rfl | h
      · exact False.elim (lt_irrefl _ hab)
      exact False.elim (hab.not_ge ((hu b h).trans hij.le))
    rcases Finset.mem_insert.mp hb with rfl | h'
    · rcases (hu a h).eq_or_lt with rfl | hlt
      · exact he
      exact he.trans (hd a h i hi' hlt)
    exact hd a h b h' hab

theorem lex_irrefl (σ : Perm (Fin k)) : ¬ LexSmaller σ σ := by
  rintro ⟨i,h,_⟩
  exact lt_irrefl _ h

theorem LexSmaller.trans (h : LexSmaller τ σ) (g : LexSmaller σ π) :
    LexSmaller τ π := by
  obtain ⟨i,hi,he⟩ := h
  obtain ⟨j,hj,hf⟩ := g
  rcases lt_trichotomy i j with h | rfl | h
  · exact ⟨i,hi.trans_eq (hf _ h),fun a ha => (he _ ha).trans (hf _ (ha.trans h))⟩
  · exact ⟨i,hi.trans hj,fun a ha => (he _ ha).trans (hf _ ha)⟩
  exact ⟨j,(he _ h).trans_lt hj,fun a ha => (he _ (ha.trans h)).trans (hf _ ha)⟩

theorem first_diff (h : τ ≠ σ) :
    ∃ i, τ i ≠ σ i ∧ ∀ j, j < i → τ j = σ j := by
  let D := Finset.univ.filter fun i => τ i ≠ σ i
  have hn : D.Nonempty := by
    by_contra hd
    exact h (Equiv.ext fun x => by_contra fun hx =>
      hd ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩⟩)
  refine ⟨D.min' hn,(Finset.mem_filter.mp (D.min'_mem hn)).2,fun j hj => ?_⟩
  by_contra e
  exact hj.not_ge (D.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩))

theorem lex_total (h : τ ≠ σ) : LexSmaller τ σ ∨ LexSmaller σ τ := by
  obtain ⟨i,hi,hf⟩ := first_diff h
  rcases hi.lt_or_gt with h | h
  · exact .inl ⟨i,h,hf⟩
  exact .inr ⟨i,h,fun j hj => (hf j hj).symm⟩

open Classical in
def beforePerm (σ : Perm (Fin k)) := Finset.univ.filter fun τ => LexSmaller τ σ

theorem lex_lt (h : LexSmaller τ σ) : (beforePerm τ).card < (beforePerm σ).card := by
  classical
  apply Finset.card_lt_card
  refine ⟨?_,?_⟩
  · intro π hm
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hm).2.trans h⟩
  intro hh
  exact lex_irrefl τ (Finset.mem_filter.mp
    (hh (show τ ∈ beforePerm σ from Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))).2

def supported (s : Finset (Fin k)) : Subgroup (Perm (Fin k)) where
  carrier := {τ | ∀ i, i ∉ s → τ i = i}
  one_mem' _ _ := rfl
  mul_mem' {a b} ha hb i hi := by
    change a (b i) = i
    rw [hb i hi,ha i hi]
  inv_mem' {a} ha i hi := a.injective ((a.apply_symm_apply i).trans (ha i hi).symm)

theorem lex_drop {s : Finset (Fin k)}
    (hd : ∀ a ∈ s, ∀ b ∈ s, a < b → σ b < σ a)
    (a : supported s) (h : a ≠ 1) : LexSmaller (σ * a.val) σ := by
  obtain ⟨i,hi,he⟩ := first_diff (show a.val ≠ 1 from fun he => h (Subtype.ext he))
  change a.val i ≠ i at hi
  change ∀ j, j < i → a.val j = j at he
  have hai : i ∈ s := by_contra fun hn => hi (a.property i hn)
  have hbi : a.val i ∈ s := by_contra fun hn => hi (a.val.injective
    (a.property (a.val i) hn))
  have hlt : i < a.val i := lt_of_not_ge fun hg =>
    hi (a.val.injective (he _ (lt_of_le_of_ne hg hi)))
  exact ⟨i,hd _ hai _ hbi hlt,fun j hj => congrArg σ (he _ hj)⟩

end Permutation
end LeanK6.IntegralTensors
