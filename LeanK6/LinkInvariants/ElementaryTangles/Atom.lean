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

public import LeanK6.LinkInvariants.HeightIntervals.Rotation
public import LeanK6.LinkInvariants.Braiding.Nested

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


inductive Mark (C : Type) where
  | create (t : C) (o : Bool)
  | erase
  | switch (s : Bool)

abbrev Token (C : Type) := ℕ × Mark C

def size (a : Row C) : ℕ := (cells a).length

@[simp] theorem size_one : size (1 : Row C) = 0 := rfl

@[simp] theorem size_strand (i : C) (o : Bool) : size (strand i o) = 1 := rfl

@[simp] theorem size_mul (a b : Row C) : size (a*b) = size a + size b := by
  simp [size,cells_mul]

theorem cells_inj {a b : Row C} (h : cells a = cells b) : a = b :=
  (pack_cells a).symm.trans ((congrArg pack h).trans (pack_cells b))

theorem separate_rows (h : a*b = c*d) (e : size a = size c) : a = c ∧ b = d := by
  have m := congrArg cells h
  rw [cells_mul,cells_mul] at m
  obtain ⟨l,r⟩ := List.append_inj m e
  exact ⟨cells_inj l,cells_inj r⟩

theorem one_cell {i j : C} {s t : Bool} (h : strand i s = strand j t) : i = j ∧ s = t := by
  have e : [(i,s)] = [(j,t)] := congrArg cells h
  simpa using e

inductive Atom : Mark C → {a b : Row C} → (a ⟶ b) → Prop where
  | birth (t : C) (o : Bool) : Atom (.create t o) (cup t o)
  | death (t : C) (o : Bool) : Atom .erase (cap t o)
  | swap (s : Bool) (i j : C) (u v : Bool) :
      Atom (.switch s) (cross s (strand i u) (strand j v))

variable {f : a ⟶ b} {g : c ⟶ d} {m : Mark C}

theorem Atom.size_eq (u : Atom m f) (v : Atom m g) : size a = size c := by
  cases u <;> cases v <;> rfl

theorem Atom.determined (u : Atom m f) (v : Atom m g) (h : a = c) : Matches f g := by
  cases u <;> cases v
  · rfl
  · obtain ⟨_,e⟩ := separate_rows h rfl
    obtain ⟨rfl,rfl⟩ := one_cell e
    rfl
  obtain ⟨p,q⟩ := separate_rows h rfl
  obtain ⟨rfl,rfl⟩ := one_cell p
  obtain ⟨rfl,rfl⟩ := one_cell q
  rfl

def tile (l r : Row C) (f : a ⟶ b) : l*a*r ⟶ l*b*r := ((𝟙 l ⊚ f) ⊚ 𝟙 r)

inductive Act : Token C → {a b : Row C} → (a ⟶ b) → Prop where
  | make (l r : Row C) {m : Mark C} {a b : Row C} {f : a ⟶ b}
      (u : Atom m f) : Act (size l,m) (tile l r f)

variable {w : Token C}

theorem Act.determined (u : Act w f) (v : Act w g) (h : a = c) : Matches f g := by
  obtain ⟨l,r,α⟩ := u
  generalize e : (size l,_) = k at v
  obtain ⟨l',r',β⟩ := v
  obtain ⟨x,rfl⟩ := Prod.mk.inj e
  obtain ⟨p,q⟩ := separate_rows h (by rw [size_mul,size_mul,x,α.size_eq β])
  obtain ⟨i,j⟩ := separate_rows p x
  exact ((Matches.id i).pair (α.determined β j)).pair (Matches.id q)

end LeanK6.Divisibility.Tokens
end

