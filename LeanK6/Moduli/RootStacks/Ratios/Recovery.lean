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

public import LeanK6.Moduli.RootStacks.Ratios.Coordinates

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 160000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open LeanK6.PeriodMaps.Spheres
open Finset Topology Filter


variable {m r : ℕ} {T U : Tree m}
variable {R S : Type} [CommRing R] [CommRing S]
variable {i j k a b : Fin m} {u v w : R}

namespace Data
variable {d : Data m R} {V : T.Vertex}

def read (d : Data m R) (i k j : Fin m) : R :=
  if h : IsUnit (d.den i k j) then (Reads.of_unit h).choose else 0

theorem reads (e : IsUnit (d.den i k j)) : d.Reads i k j (d.read i k j) := by
  rw [read,dite_eq_left e]
  exact (Reads.of_unit e).choose_spec

theorem Reads.read_eq (h : d.Reads i k j u) : d.read i k j = u := (reads h.unit).unique h

def pos (d : Data m R) (V : T.Vertex) (k : Fin m) := d.read (first V) k (second V)

def shape (d : Data m R) (T : Tree m) (s : T.Free) := d.pos s.1 s.2.val

def normal (d : Data m R) (T : Tree m) (X : T.Node) :=
  d.read (first X.val) (second X.val) (other X)

theorem pos_first (d : Data m R) (V : T.Vertex) : d.pos V (first V) = 0 :=
  (Reads.zero d _ _).read_eq

theorem pos_second (d : Data m R) (V : T.Vertex) : d.pos V (second V) = 1 :=
  (Reads.one d (anchors V).ne).read_eq

theorem place_eq (d : Data m R) (h : Canonical V i) : place (d.shape T) V i = d.pos V i := by
  by_cases u : i = first V
  · subst i
    simp [place,(canonical_first V).rep,(anchors V).ne,pos_first]
  by_cases v : i = second V
  · subst i
    simp [place,(canonical_second V).rep,pos_second]
  unfold place
  rw [h.rep]
  dsimp only
  rw [ite_eq_right v,dite_eq_left ⟨h,u,v⟩]
  rfl

theorem place_parent (d : Data m R) {X : T.Node} (hi : i ∈ X.val.val) :
    place (d.shape T) (T.parent X) i = d.pos (T.parent X) (first X.val) := by
  rw [← d.place_eq (canonical_base X)]
  unfold place
  rw [rep_parent hi,(canonical_base X).rep]

theorem width_eq (d : Data m R) (X : T.Node) :
    width (d.shape T) X =
      d.pos (T.parent X) (other X) - d.pos (T.parent X) (first X.val) := by
  rw [width,d.place_eq (canonical_other X),d.place_eq (canonical_base X)]

namespace Fits

theorem finite (h : d.Fits T) (f : T.Fork V.val i j) (hk : k ∈ V.val) :
    d.Reads i k j (d.read i k j) :=
  reads (h i j f.ne k (f.join_eq.symm ▸ hk))

theorem pos (h : d.Fits T) (hk : k ∈ V.val) :
    d.Reads (first V) k (second V) (d.pos V k) := h.finite (anchors V) hk

theorem affine (h : d.Fits T) (f : T.Fork V.val i j) (hk : k ∈ V.val) :
    d.pos V k = d.pos V i + (d.pos V j - d.pos V i) * d.read i k j :=
  (h.pos hk).unique (Reads.compose (anchors V).ne f.ne (h.pos f.left) (h.pos f.right)
    (h.finite f hk))

theorem lengths_eq (h : d.Fits T) (X : T.Node) :
    lengths (d.shape T) (d.normal T) X =
      d.pos (T.parent X) (second X.val) - d.pos (T.parent X) (first X.val) := by
  rw [lengths,width_eq,normal,h.affine (upper_fork X)
    ((T.parent_above X).1 (canonical_second _).1)]
  ring

theorem child (h : d.Fits T) {X : T.Node} (hi : i ∈ X.val.val) :
    d.pos (T.parent X) i = d.pos (T.parent X) (first X.val) +
      lengths (d.shape T) (d.normal T) X * d.pos X.val i := by
  have le := (T.parent_above X).1
  rw [h.lengths_eq]
  exact (h.pos (le hi)).unique (Reads.compose (anchors (T.parent X)).ne (anchors X.val).ne
    (h.pos (le (first_mem _))) (h.pos (le (canonical_second _).1)) (h.pos hi))

theorem spread_eq (h : d.Fits T) (V : T.Vertex) (hi : i ∈ V.val) :
    spread (d.shape T) (lengths (d.shape T) (d.normal T)) V i = d.pos V i := by
  rw [spread]
  split
  next x =>
    have e := x.choose_spec.1
    have g := x.choose_spec.2
    generalize x.choose = X at e g ⊢
    have lt : X.val.val ⊂ V.val := e ▸ T.parent_above X
    rw [h.spread_eq X.val g,← e,d.place_parent g]
    exact (h.child g).symm
  next x =>
    have can : Canonical V i := branch_single hi x ▸ canonical_rep hi
    rw [add_zero,d.place_eq can]
termination_by V.val.card
decreasing_by exact card_lt_card lt

end Fits
end Data

end LeanK6.Divisibility.RootAlgebra.Ratios
end
