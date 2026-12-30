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
public import LeanK6.LinkInvariants.HeightOrdering.Moves

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanK6.Divisibility.Layering

open LeanK6.Divisibility.Braiding LeanK6.Statements.Links CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 5000
set_option synthInstance.maxSize 5500

variable {C : Type}

open LinkPosition (Move Event)

variable {V : Type*} {depth : V → ℤ} {s t u : List V} {i j : V}

def Aligned (depth : V → ℤ) (s t : List V) : Prop :=
  ∀ d, restrict depth (only d) s = restrict depth (only d) t

inductive Adjacent (depth : V → ℤ) : List V → List V → Prop where
  | refl (s : List V) : Adjacent depth s s
  | swap (l r : List V) (i j : V) (different : depth i ≠ depth j) :
      Adjacent depth (l ++ i :: j :: r) (l ++ j :: i :: r)
  | trans {s t u : List V} (h : Adjacent depth s t) (k : Adjacent depth t u) : Adjacent depth s u

def Exchange (depth : V → ℤ) : Move V → Prop
  | .cross i j over => depth i ≠ depth j ∧ (over = true ↔ depth i > depth j)
  | _ => False

theorem Exchange.respects {m : Move V} (h : Exchange depth m) : Respects depth m := by
  cases m with
  | cross => exact fun _ => h.2
  | _ => contradiction

theorem Exchange.dropped {m : Move V} (h : Exchange depth m) (d : ℤ) :
    selected depth (only d) m = false := by
  cases m with
  | cross i j s =>
    by_cases hi : depth i = d
    · have hj : depth j ≠ d := fun hj => h.1 (hi.trans hj.symm)
      simp [selected, only, hj]
    · simp [selected, only, hi]
  | _ => contradiction

theorem Exchange.aligned {e : Event V} (h : Exchange depth e.move) : Aligned depth e.src e.tgt :=
  fun d => cut_unselected depth (only d) e h.respects (h.dropped d)

theorem restrict_cons (depth : V → ℤ) (d : ℤ) (i : V) (s : List V) :
    restrict depth (only d) (i :: s) =
      if depth i = d then i :: restrict depth (only d) s else restrict depth (only d) s := by
  simp [restrict, only, List.filter_cons]

namespace Aligned

@[refl] theorem refl (s) : Aligned depth s s := fun _ => rfl

@[symm] theorem symm (h : Aligned depth s t) : Aligned depth t s := fun d => (h d).symm

theorem trans (h : Aligned depth s t) (k : Aligned depth t u) : Aligned depth s u :=
  fun d => (h d).trans (k d)

theorem cons (h : Aligned depth s t) (i : V) : Aligned depth (i :: s) (i :: t) := by
  intro d
  rw [restrict_cons, restrict_cons, h d]

theorem cancel (h : Aligned depth (i :: s) (i :: t)) : Aligned depth s t := by
  intro d
  have k := h d
  rw [restrict_cons, restrict_cons] at k
  split at k
  · exact (List.cons.inj k).2
  · exact k

theorem empty (h : Aligned depth [] t) : t = [] := by
  cases t with
  | nil => rfl
  | cons i t =>
    have k := h (depth i)
    rw [restrict_cons, ite_eq_left rfl] at k
    contradiction

end Aligned

namespace Adjacent

theorem cons (h : Adjacent depth s t) (i : V) : Adjacent depth (i :: s) (i :: t) := by
  induction h with
  | refl => exact .refl _
  | swap l r j k h => exact .swap (i :: l) r j k h
  | trans _ _ ih ik => exact .trans ih ik

@[symm] theorem symm (h : Adjacent depth s t) : Adjacent depth t s := by
  induction h with
  | refl => exact .refl _
  | swap l r j k h => exact .swap l r k j h.symm
  | trans _ _ ih ik => exact .trans ik ih

theorem aligned (h : Adjacent depth s t) : Aligned depth s t := by
  induction h with
  | refl => exact .refl _
  | trans _ _ ih ik => exact ih.trans ik
  | swap l r i j h =>
    intro d
    simp only [restrict_append, restrict_cons]
    by_cases hi : depth i = d
    · have hj : depth j ≠ d := fun hj => h (hi.trans hj.symm)
      simp [hj, hi]
    · simp [hi]

theorem pull (h : restrict depth (only (depth i)) t = i :: u) :
    ∃ r, Adjacent depth t (i :: r) := by
  induction t with
  | nil => contradiction
  | cons j t ih =>
    rw [restrict_cons] at h
    split at h
    · obtain ⟨rfl,_⟩ := List.cons.inj h
      exact ⟨_,.refl _⟩
    · rename_i hn
      obtain ⟨r,a⟩ := ih h
      exact ⟨j :: r, (a.cons j).trans (.swap [] r j i hn)⟩

end Adjacent

theorem Aligned.adjacent (h : Aligned depth s t) : Adjacent depth s t := by
  induction s generalizing t with
  | nil =>
    rw [h.empty]
    exact .refl _
  | cons i s ih =>
    have hi := (h (depth i)).symm
    rw [restrict_cons, ite_eq_left rfl] at hi
    obtain ⟨r,a⟩ := Adjacent.pull hi
    exact ((ih (h.trans a.aligned).cancel).cons i).trans a.symm

theorem aligned_iff : Aligned depth s t ↔ Adjacent depth s t :=
  ⟨Aligned.adjacent, Adjacent.aligned⟩

end LeanK6.Divisibility.Layering
end

