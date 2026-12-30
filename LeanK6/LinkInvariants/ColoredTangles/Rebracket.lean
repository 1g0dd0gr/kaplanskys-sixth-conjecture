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

public import LeanK6.LinkInvariants.ColoredTangles.Cut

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

theorem sep_forward (π : C → D) (f : I → Ends D) (r l : List I) :
    Forward π (separate f r l) := by
  induction l with
  | nil => exact Forward.leftInv _ _
  | cons i l ih =>
    cases l with
    | nil => exact Forward.wires _ _
    | cons j l => exact Forward.stack (Forward.beside (Forward.wires _ _) ih) (Forward.assocInv _ _ _ _)

theorem comb_backward (π : C → D) (f : I → Ends D) (r l : List I) :
    Backward π (combine f r l) := by
  induction l with
  | nil => exact Backward.left _ _
  | cons i l ih =>
    cases l with
    | nil => exact Backward.wires _ _
    | cons j l => exact Backward.stack (Backward.assoc _ _ _ _) (Backward.beside (Backward.wires _ _) ih)

theorem Labels.sep (u : Labels π f g l) (v : Labels π f g r) :
    Tint π (separate f r l) (separate g r l) := by
  induction l with
  | nil => exact .leftInv v.onRow
  | cons i l ih =>
    have a := u i (.head _)
    have b : Labels π f g l := fun j hj => u j (.tail _ hj)
    cases l with
    | nil => exact .wires (.pair a v.onRow)
    | cons j l =>
      exact .stack (.beside (.wires a) (ih b)) (.assocInv a b.onBlock v.onRow)

theorem Labels.comb (u : Labels π f g l) (v : Labels π f g r) :
    Tint π (combine f r l) (combine g r l) := by
  induction l with
  | nil => exact .left v.onRow
  | cons i l ih =>
    have a := u i (.head _)
    have b : Labels π f g l := fun j hj => u j (.tail _ hj)
    cases l with
    | nil => exact .wires (.pair a v.onRow)
    | cons j l =>
      exact .stack (.assoc a b.onBlock v.onRow) (.beside (.wires a) (ih b))

theorem Fixed.atLeft {p : Tangle D (row f r) (row f t)} (u : Fixed π p) (l : List I) :
    Fixed π (besideLeft f p l) := by
  induction l with
  | nil => exact u
  | cons _ _ ih => exact Fixed.beside (Forward.fixed (Forward.wires _ _)) ih

theorem Tint.atLeft {p : Tangle D (row f r) (row f t)}
    {q : Tangle C (row g r) (row g t)} (u : Tint π p q) (v : Labels π f g l) :
    Tint π (besideLeft f p l) (besideLeft g q l) := by
  induction l with
  | nil => exact u
  | cons _ _ ih =>
    exact .beside (.wires (v _ (.head _))) (ih (fun j hj => v j (.tail _ hj)))

theorem peel_left {p : Tangle D (row f r) (row f t)}
    {q : Tangle C (row g (l ++ r)) (row h (l ++ t))}
    (u : Tint π (besideLeft f p l) q) :
    (∀ i ∈ l, g i = h i) ∧ ∃ w : Tangle C (row g r) (row h t), Tint π p w := by
  induction l with
  | nil => exact ⟨fun _ v => (List.not_mem_nil v).elim,_,u⟩
  | cons i l ih =>
    simp only [besideLeft,List.cons_append,row] at u q
    obtain ⟨_,_,_,_,_,_,v,r,a,b,_⟩ := u.beside_inv
    obtain ⟨e₁,rfl⟩ := Ends.beside.inj a
    obtain ⟨e₂,rfl⟩ := Ends.beside.inj b
    obtain ⟨s,w⟩ := ih r
    refine ⟨?_,w⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl|a
    · exact e₁.trans ((v.wires_inv.2.1).symm.trans e₂.symm)
    exact s j a

theorem peel_middle {s : List I}
    {p : Tangle D (block f s) (block f t)}
    {q : Tangle C (row g (s ++ r)) (row h (t ++ r))}
    (u : Tint π (separate f r s ≫ (p ⊠ wires (row f r) ≫ combine f r t)) q) :
    (∀ i ∈ r, g i = h i) ∧ ∃ w : Tangle C (block g s) (block h t), Tint π p w := by
  have m := (Labels.of_row u.ends.1).append
  have n := (Labels.of_row u.ends.2).append
  obtain ⟨_,_,_,x,b,rfl⟩ := u.stack_inv
  obtain ⟨_,_,_,a,y,rfl⟩ := b.stack_inv
  obtain ⟨e₁,_⟩ := sep_forward _ _ _ _ x (m.1.sep m.2)
  obtain ⟨e₂,_⟩ := comb_backward _ _ _ _ y (n.1.comb n.2)
  obtain ⟨_,_,_,_,_,_,j,k,l,s,_⟩ := a.beside_inv
  obtain ⟨rfl,w⟩ := Ends.beside.inj (e₁.symm.trans l)
  obtain ⟨rfl,z⟩ := Ends.beside.inj (e₂.symm.trans s)
  exact ⟨rows_eq (w.trans (k.wires_inv.2.1.symm.trans z.symm)),_,j⟩

end LeanK6.Divisibility.Tints
end

