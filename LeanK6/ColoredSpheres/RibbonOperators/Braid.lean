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

public import LeanK6.ColoredSpheres.RibbonOperators.Cell

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # The Artin presentation acts on all tensor words with labels -/
noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
namespace LeanK6.ColoredSpheres.Braid
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

namespace RibbonOperators
open LeanK6.GroundField LeanK6.PeriodMaps.InvariantIntegral
universe u v w
variable {k : Type u} {J : Type v} [Field k] [Ring J] [HopfAlgebra k J]

variable {I : Type w} (C : I → Label k J) {n : ℕ} {d : Fin n → ℕ} (e : J ≃ₐ[k] SplitAlg k d)
  (T : Crossing k J)

local notation "U" => fun p => Label.X (wordOf C p)
local notation "A" => fun p => Label.act (wordOf C p)

open DiskBraids

variable (m : ℕ)

def tag (i : ℕ) (z : Bundle C) : Bundle C :=
  if z.1.length = m then cell C _ (edge C T i z.1 z.2) else z

theorem tag_yes (i : ℕ) {p : List I} (h : p.length = m) (x : U p) :
    tag C T m i (cell C p x) = cell C _ (edge C T i p x) :=
  ite_eq_left h

theorem tag_no (i : ℕ) {p : List I} (h : p.length ≠ m) (x : U p) :
    tag C T m i (cell C p x) = cell C p x :=
  ite_eq_right h

theorem tag_fst (i : ℕ) (z : Bundle C) :
    (tag C T m i z).1 = swapper m i z.1 := by
  rw [tag,switch_apply]
  split <;> rfl

theorem tag_bij (i : ℕ) : Function.Bijective (tag C T m i) := by
  constructor
  · rintro ⟨p,x⟩ ⟨q,y⟩ h
    have hp : swapper m i p = swapper m i q :=
      (tag_fst C T m i ⟨p,x⟩).symm.trans ((congrArg Sigma.fst h).trans (tag_fst C T m i ⟨q,y⟩))
    have he := (swapper m i).injective hp
    subst q
    change tag C T m i (cell C p x) = tag C T m i (cell C p y) at h
    by_cases h0 : p.length = m
    · rw [tag_yes _ _ _ _ h0,tag_yes _ _ _ _ h0] at h
      rw [(edge C T i p).injective (cell_inj C h)]
    · rwa [tag_no _ _ _ _ h0,tag_no _ _ _ _ h0] at h
  · rintro ⟨p,x⟩
    by_cases h0 : p.length = m
    · have aux (q : List I) (h : q.length = m) (x : U (exchange i q)) :
          ∃ z, tag C T m i z = cell C (exchange i q) x :=
        ⟨cell C q ((edge C T i q).symm x),by rw [tag_yes C T m i h,LinearEquiv.apply_symm_apply]⟩
      have h' := aux (exchange i p) ((exchange_perm i p).length_eq.trans h0)
      rw [exchange_twice] at h'
      exact h' x
    · exact ⟨_,tag_no C T m i h0 x⟩

def sigma (i : ℕ) : Equiv.Perm (Bundle C) := Equiv.ofBijective _ (tag_bij C T m i)

theorem sigma_relations : Relations m (sigma C T m) := by
  have yes (i : ℕ) {p : List I} (h : p.length = m) (x : U p) :
      sigma C T m i (cell C p x) = cell C _ (edge C T i p x) := tag_yes _ _ _ i h x
  have no (i : ℕ) {p : List I} (h : p.length ≠ m) (x : U p) :
      sigma C T m i (cell C p x) = cell C p x := tag_no _ _ _ i h x
  have he (i : ℕ) (p : List I) : (exchange i p).length = p.length := (exchange_perm _ _).length_eq
  constructor
  · intro i h
    apply Equiv.Perm.ext
    rintro ⟨p,x⟩
    change sigma C T m i (cell C p x) = cell C p x
    by_cases hp : p.length = m
    · rw [yes i hp]
      exact edge_small C T i p (by omega) x
    · exact no i hp x
  · intro i j h
    apply Equiv.Perm.ext
    rintro ⟨p,x⟩
    change sigma C T m i (sigma C T m j (cell C p x)) =
      sigma C T m j (sigma C T m i (cell C p x))
    by_cases hp : p.length = m
    · rw [yes j hp,yes i ((he j p).trans hp),yes i hp,yes j ((he i p).trans hp)]
      exact edge_far C T i j h p x
    · rw [no j hp,no i hp,no j hp]
  · intro i h
    apply Equiv.Perm.ext
    rintro ⟨p,x⟩
    change sigma C T m i (sigma C T m (i+1) (sigma C T m i (cell C p x))) =
      sigma C T m (i+1) (sigma C T m i (sigma C T m (i+1) (cell C p x)))
    by_cases hp : p.length = m
    · rw [yes i hp,yes (i+1) ((he i p).trans hp),yes i (by simp only [he,hp]),
        yes (i+1) hp,yes i ((he (i+1) p).trans hp),yes (i+1) (by simp only [he,hp])]
      exact edge_three C T i p (by omega) x
    · simp only [no _ hp]

def braidOf : DiskBraids.Disk m →* Equiv.Perm (Bundle C) := (sigma_relations C T m).lift

abbrev braid := braidOf (letter e) T m

@[simp] theorem braid_gen (i : ℕ) :
    braidOf C T m (gen m i) = sigma C T m i :=
  (sigma_relations C T m).lift_gen i

variable {m}
def Tracks (g : DiskBraids.Disk m) {p q : List I} (f : U p ≃ₗ[k] U q) : Prop :=
  ∀ z, braidOf C T m g (cell C p z) = cell C q (f z)

end RibbonOperators
end LeanK6.ColoredSpheres.Braid

