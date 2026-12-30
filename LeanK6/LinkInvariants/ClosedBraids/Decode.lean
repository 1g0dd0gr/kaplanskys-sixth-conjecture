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
public import LeanK6.LinkInvariants.ClosedBraids.Words
public import LeanK6.LinkInvariants.Braiding.BraidClosure

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanK6.Divisibility.SpatialBraid

open LeanK6.ColoredSpheres.Braid LeanK6.PeriodMaps.Sphere.Geo

variable {m : ℕ}

open LeanK6.Divisibility.Braiding LeanK6.Statements.Links CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5000
set_option maxRecDepth 5200

variable {C : Type} {p q r p' q' r' : List C}

abbrev Step := ℕ × Bool

def step (a : Letter m) : Step := (a.edge.i, a.over)

def farther (a : Step) : Step := (a.1 + 1, a.2)

theorem step_shift (a : Letter m) : step (shift a) = farther (step a) := rfl

inductive Atom : Step → (p q : List C) → (row p ⟶ row q) → Prop
  | front (s : Bool) (i j : C) (p : List C) :
    Atom (0, s) (i :: j :: p) (j :: i :: p) (cross s (pos i) (pos j) ⊚ 𝟙 (row p))
  | next {k : ℕ} {s : Bool} {p q : List C} {f : row p ⟶ row q} (i : C) (h : Atom (k, s) p q f) :
    Atom (k + 1, s) (i :: p) (i :: q) (𝟙 (pos i) ⊚ f)

inductive Decodes : List Step → (p q : List C) → (row p ⟶ row q) → Prop
  | nil (p : List C) : Decodes [] p p (𝟙 (row p))
  | cons {a : Step} {w : List Step} {p q r : List C} {f : row p ⟶ row q} {g : row q ⟶ row r}
    (ha : Atom a p q f) (hw : Decodes w q r g) : Decodes (a :: w) p r (f ≫ g)

variable {a : Step} {v w : List Step} {f : row p ⟶ row q}

theorem Atom.one (ha : Atom a p q f) : Decodes [a] p q f := by
  simpa only [Category.comp_id] using Decodes.cons ha (.nil q)

theorem Decodes.append {g : row q ⟶ row r}
    (hv : Decodes v p q f) (hw : Decodes w q r g) : Decodes (v ++ w) p r (f ≫ g) := by
  induction hv with
  | nil => simpa using hw
  | cons ha _ ih =>
    rw [List.cons_append, Category.assoc]
    exact .cons ha (ih hw)

theorem Decodes.shift (hv : Decodes v p q f) (i : C) :
    Decodes (v.map farther) (i :: p) (i :: q) (𝟙 (pos i) ⊚ f) := by
  induction hv with
  | nil p =>
    rw [both_id]
    exact .nil _
  | cons ha _ ih =>
    have h := Decodes.cons (ha.next i) ih
    erw [both_comp, Category.id_comp] at h
    exact h

theorem Atom.determined {g : row p ⟶ row q'}
    (hf : Atom a p q f) (hg : Atom a p q' g) : q = q' ∧ HEq f g := by
  induction hf generalizing q' with
  | front => cases hg; exact ⟨rfl, HEq.rfl⟩
  | next i h ih =>
    cases hg with
    | next _ h' =>
      obtain ⟨rfl, e⟩ := ih h'
      rw [eq_of_heq e]
      exact ⟨rfl, HEq.rfl⟩

theorem Decodes.determined {g : row p ⟶ row q'}
    (hf : Decodes w p q f) (hg : Decodes w p q' g) : q = q' ∧ HEq f g := by
  induction hf generalizing q' with
  | nil => cases hg; exact ⟨rfl, HEq.rfl⟩
  | cons ha _ ih =>
    cases hg with
    | cons ha' hv' =>
      obtain ⟨rfl, h⟩ := ha.determined ha'
      obtain ⟨rfl, k⟩ := ih hv'
      rw [eq_of_heq h, eq_of_heq k]
      exact ⟨rfl, HEq.rfl⟩

theorem decodes_letters (u : Script p q) (m : ℕ) (hp : p.length = m) :
    Decodes ((letters u m hp).map step) p q u.read := by
  induction u generalizing m with
  | wires p => rw [Script.read_id, letters]; exact .nil p
  | positive i j p =>
    rw [Script.read_positive, letters]
    exact (Atom.front true i j p).one
  | negative i j p =>
    rw [Script.read_negative, letters]
    exact (Atom.front false j i p).one
  | push i u ih =>
    subst m
    erw [Script.read_push, letters, List.map_map]
    have h := (ih _ rfl).shift i
    rw [List.map_map] at h
    exact h
  | cat u v ih ik =>
    rw [Script.read_cat, letters, List.map_append]
    exact (ih _ hp).append (ik _ _)

end LeanK6.Divisibility.SpatialBraid
end

