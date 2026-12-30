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

public import LeanK6.LinkInvariants.ElementaryTangles.Atom

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Tokens
open Braiding Layering LeanK6.Statements.Links CategoryTheory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6200
set_option synthInstance.maxHeartbeats 160000
variable {C : Type} {a b c d x y z : Row C}


variable {f : a ⟶ b} {g : c ⟶ d} {h : b ⟶ x} {e : Token C} {es fs : List (Token C)}

def shift (n : ℕ) (t : Token C) : Token C := (n+t.1,t.2)

@[simp] theorem shift_zero : shift (C:=C) 0 = id := by
  funext t; simp [shift]

@[simp] theorem shift_comp (n m : ℕ) :
    shift (C:=C) n ∘ shift m = shift (n+m) := by
  funext t; simp [shift,Nat.add_assoc]

theorem Act.left (u : Act e f) (x : Row C) : Act (shift (size x) e) (𝟙 x ⊚ f) := by
  obtain ⟨l,r,α⟩ := u
  have v := Act.make (x*l) r α
  unfold tile at v ⊢
  rw [size_mul,pair_pad,pad_mix x] at v
  exact v

theorem Act.right (u : Act e f) (x : Row C) : Act e (f ⊚ 𝟙 x) := by
  obtain ⟨l,r,α⟩ := u
  have v := Act.make l (r*x) α
  unfold tile at v ⊢
  rw [pad_pair] at v
  exact v

inductive Sequence : List (Token C) → {a b : Row C} → (a ⟶ b) → Prop where
  | empty (a : Row C) : Sequence [] (𝟙 a)
  | step {a b c : Row C} {f : a ⟶ b} {g : b ⟶ c}
      {e : Token C} {es : List (Token C)}
      (u : Act e f) (v : Sequence es g) : Sequence (e::es) (f ≫ g)

namespace Sequence

theorem single (u : Act e f) : Sequence [e] f := by
  simpa only [Category.comp_id] using step u (empty _)

theorem atom {m : Mark C} (u : Atom m f) : Sequence [(0,m)] f := by
  simpa only [tile,nil_both,both_nil,size_one] using single (Act.make 1 1 u)

theorem replace (u : Sequence es f) (h : Matches f g) : Sequence es g := by
  obtain ⟨rfl,rfl,e⟩ := h
  rwa [← eq_of_heq e]

theorem append (u : Sequence es f) (v : Sequence fs h) : Sequence (es++fs) (f ≫ h) := by
  induction u generalizing x with
  | empty => simpa
  | step u _ ih =>
    rw [List.cons_append,Category.assoc]
    exact step u (ih v)

theorem left (u : Sequence es f) (x : Row C) :
    Sequence (es.map (shift (size x))) (𝟙 x ⊚ f) := by
  induction u with
  | empty => rw [List.map_nil,both_id]; exact empty _
  | step a u ih =>
    rw [List.map_cons,← pad_left]
    exact step (a.left x) ih

theorem right (u : Sequence es f) (x : Row C) :
    Sequence es (f ⊚ 𝟙 x) := by
  induction u with
  | empty => rw [both_id]; exact empty _
  | step a u ih =>
    rw [← pad_right]
    exact step (a.right x) ih

theorem determined (u : Sequence es f) (v : Sequence es g) (e : a = c) :
    Matches f g := by
  induction u generalizing c d with
  | empty => cases v; exact Matches.id e
  | step u _ ih =>
    cases v with
    | step w h =>
      have s := u.determined w e
      exact s.stack (ih h s.tgt)

end Sequence

end LeanK6.Divisibility.Tokens
end

