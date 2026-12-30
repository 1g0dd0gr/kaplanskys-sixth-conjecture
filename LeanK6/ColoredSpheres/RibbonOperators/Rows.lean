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

public import LeanK6.ColoredSpheres.RibbonOperators.BraidGenerators

@[expose] public section

/-! # First strand normal forms modulo the generator squares -/
noncomputable section
namespace LeanK6.ColoredSpheres.Braid.DiskBraids

variable {G : Type*} [Group G] (m : ℕ)

variable {m} {b : ℕ → G}

def row (b : ℕ → G) : ℕ → G
  | 0 => 1
  | t+1 => b t * row b t

theorem row_far (h : Relations m b) {i t : ℕ} (hi : t < i) :
    Commute (b i) (row b t) := by
  induction t with
  | zero => exact Commute.one_right _
  | succ t ih =>
    rw [row]
    exact Commute.mul_right (h.far t i hi).symm (ih (by omega))

theorem row_shift (h : Relations m b) {i t : ℕ} (hi : i+1 < t) (ht : t < m) :
    b i * row b t = row b t * b (i+1) := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases he : t = i+1
    · subst t
      rw [row,row,← mul_assoc,← mul_assoc,h.three i (by omega)]
      simp only [mul_assoc]
      rw [(row_far h (show i < i+1 by omega)).eq]
    · rw [row,← mul_assoc,h.far i t (by omega),mul_assoc,ih (by omega) (by omega),mul_assoc]

def remnant (b : ℕ → G) : Subgroup G := Subgroup.closure (Set.range fun i => b (i+1))

theorem remnant_succ (b : ℕ → G) (i : ℕ) : b (i+1) ∈ remnant b :=
  Subgroup.subset_closure ⟨i,rfl⟩

theorem row_reduce (h : Relations (m+1) b) (sq : ∀ i, b i * b i = 1)
    (i t : ℕ) (ht : t ≤ m) :
    ∃ u ≤ m, ∃ y ∈ remnant b, b i * row b t = row b u * y := by
  by_cases hin : m ≤ i
  · exact ⟨t,ht,1,Subgroup.one_mem _,by rw [h.small i (by omega),one_mul,mul_one]⟩
  by_cases he : t = i
  · subst t
    exact ⟨i+1,by omega,1,Subgroup.one_mem _,by rw [row,mul_one]⟩
  by_cases he' : t = i+1
  · subst t
    exact ⟨i,by omega,1,Subgroup.one_mem _,by rw [row,← mul_assoc,sq,one_mul,mul_one]⟩
  by_cases hlt : i+1 < t
  · exact ⟨t,ht,_,remnant_succ b i,row_shift h hlt (by omega)⟩
  have ht' : t < i := by omega
  obtain ⟨j,rfl⟩ : ∃ j, i = j+1 := ⟨i-1,by omega⟩
  exact ⟨t,ht,_,remnant_succ b j,(row_far h ht').eq⟩

theorem row_normal (h : Relations (m+1) b) (sq : ∀ i, b i * b i = 1)
    {x : G} (hx : x ∈ Subgroup.closure (Set.range b)) :
    ∃ t ≤ m, ∃ y ∈ remnant b, x = row b t * y := by
  have step (i : ℕ) (x : G) (he : ∃ t ≤ m, ∃ y ∈ remnant b, x = row b t * y) :
      ∃ t ≤ m, ∃ y ∈ remnant b, b i * x = row b t * y := by
    obtain ⟨t,ht,y,hy,rfl⟩ := he
    obtain ⟨u,hu,z,hz,he⟩ := row_reduce h sq i t ht
    exact ⟨u,hu,_,(remnant b).mul_mem hz hy,by rw [← mul_assoc,he,mul_assoc]⟩
  induction hx using Subgroup.closure_induction_left with
  | one => exact ⟨0,by omega,1,Subgroup.one_mem _,by rw [row,mul_one]⟩
  | mul_left a ha y _ ih =>
    obtain ⟨i,rfl⟩ := ha
    exact step i y ih
  | inv_mul_cancel a ha y _ ih =>
    obtain ⟨i,rfl⟩ := ha
    rw [inv_eq_of_mul_eq_one_right (sq i)]
    exact step i y ih

theorem finite_span (h : Relations m b) (sq : ∀ i, b i * b i = 1) :
    (Subgroup.closure (Set.range b) : Set G).Finite := by
  induction m generalizing b with
  | zero =>
    have h₀ : Subgroup.closure (Set.range b) ≤ ⊥ := by
      rw [Subgroup.closure_le]
      rintro _ ⟨i,rfl⟩
      exact Subgroup.mem_bot.mpr (h.small i (by omega))
    exact (Set.finite_singleton (1 : G)).subset h₀
  | succ m ih =>
    have hu : (remnant b : Set G).Finite := ih h.tail (fun i => sq (i+1))
    apply ((Set.finite_Iic m).prod hu |>.image (fun z => row b z.1 * z.2)).subset
    intro x hx
    obtain ⟨t,ht,y,hy,rfl⟩ := row_normal h sq hx
    exact ⟨(t,y),⟨ht,hy⟩,rfl⟩
end LeanK6.ColoredSpheres.Braid.DiskBraids

