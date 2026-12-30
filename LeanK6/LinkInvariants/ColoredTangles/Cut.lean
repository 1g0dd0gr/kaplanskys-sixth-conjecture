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

public import LeanK6.LinkInvariants.ColoredTangles.Form
public import LeanK6.LinkInvariants.GeneralPosition.Twisted

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Tints
open LeanK6.Statements.Links Ends Tangle
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 6200
set_option synthInstance.maxSize 7000
variable {C D : Type} {π : C → D}
    {a b c d x y z u v w : Ends D} {A B E F X Y Z U V W : Ends C}

open LinkPosition
variable {I : Type} {σ : Equiv.Perm I} {ξ η ζ : I → ℝ} {col : I → D}
  {k : I → ℤ} {es : List (Event I)} {e : Event I} {m : Move I}
  {f : I → Ends D} {g h : I → Ends C} {l r t : List I}
  {α β γ : I → C}

def Labels (π : C → D) (f : I → Ends D) (g : I → Ends C) (l : List I) : Prop :=
  ∀ i ∈ l, Label π (f i) (g i)

theorem Labels.onRow (u : Labels π f g l) : Label π (row f l) (row g l) := by
  induction l with
  | nil => exact .nil
  | cons i l ih =>
    exact .pair (u i (.head _)) (ih (fun j v => u j (.tail _ v)))

theorem Labels.onBlock (u : Labels π f g l) : Label π (block f l) (block g l) := by
  induction l with
  | nil => exact .nil
  | cons i l ih =>
    cases l with
    | nil => exact u i (.head _)
    | cons j l => exact .pair (u i (.head _)) (ih (fun j v => u j (.tail _ v)))

theorem Labels.of_row (u : Label π (row f l) (row g l)) : Labels π f g l := by
  induction l with
  | nil => exact fun _ v => (List.not_mem_nil v).elim
  | cons i l ih =>
    simp only [row] at u
    cases u with | pair p q =>
    intro j hj
    rcases List.mem_cons.mp hj with rfl|v
    · exact p
    exact ih q j v

theorem Labels.append (u : Labels π f g (l ++ r)) : Labels π f g l ∧ Labels π f g r :=
  ⟨fun i v => u i (List.mem_append_left _ v),fun i v => u i (List.mem_append_right _ v)⟩

theorem row_find [Nonempty C] (u : Label π (row (label σ η col) l) A) (nd : l.Nodup) :
    ∃ α : I → C, A = row (label σ η α) l := by
  induction l generalizing A with
  | nil => cases u; exact ⟨Classical.arbitrary _,rfl⟩
  | cons i l ih =>
    rw [List.nodup_cons] at nd
    simp only [row,label] at u
    cases u with | pair p q =>
    cases p
    rename_i j hj
    obtain ⟨α,rfl⟩ := ih q nd.2
    let β := Function.update α i j
    have aux (l : List I) (hn : i ∉ l) : row (label σ η α) l = row (label σ η β) l := by
      induction l with
      | nil => rfl
      | cons k l ih =>
        simp only [List.mem_cons,not_or] at hn
        rw [row,row,ih hn.2]
        unfold label
        simp [β,Ne.symm hn.1]
    exact ⟨β,by rw [row,aux l nd.1]; simp [label,β]⟩

theorem label_eq {i : I} (u : label σ η α i = label σ η β i) : α i = β i :=
  (Ends.strand.inj u).1

theorem label_refines {i : I} (u : Label π (label σ η col i) (label σ η α i)) :
    π (α i) = col i := by
  unfold label at u
  cases u
  assumption

theorem rows_eq (u : row g l = row h l) (i : I) (hi : i ∈ l) : g i = h i := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    obtain ⟨a,b⟩ := Ends.beside.inj u
    rcases List.mem_cons.mp hi with rfl|v
    · exact a
    exact ih b v

theorem row_congr (u : ∀ i ∈ l, g i = h i) : row g l = row h l := by
  induction l with
  | nil => rfl
  | cons j l ih => rw [row,row,u _ (.head _),ih (fun i v => u i (.tail _ v))]

end LeanK6.Divisibility.Tints
end

