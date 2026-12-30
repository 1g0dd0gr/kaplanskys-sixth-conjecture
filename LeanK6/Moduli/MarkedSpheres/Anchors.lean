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

public import LeanK6.Moduli.MarkedSpheres.Contraction

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open LeanK6.PeriodMaps.Spheres
open Topology Filter Finset
open scoped Classical

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}

namespace Tree

variable {C : Tree m} {V U : C.Vertex} {i j : Fin m}

theorem inhab (V : C.Vertex) : V.val.Nonempty := by
  obtain ⟨i,j,f⟩ := C.at_vertex V.property
  exact ⟨i,f.left⟩

def first (V : C.Vertex) : Fin m := V.val.min' (inhab V)

theorem first_mem (V : C.Vertex) : first V ∈ V.val := min'_mem _ _

theorem first_le (h : i ∈ V.val) : first V ≤ i := min'_le _ _ h

def Canonical (V : C.Vertex) (i : Fin m) : Prop :=
  i ∈ V.val ∧ ∀ j ∈ V.val, C.point V.val j = C.point V.val i → i ≤ j

def branch (V : C.Vertex) (i : Fin m) :=
  V.val.filter fun j => C.point V.val j = C.point V.val i

theorem hits (h : i ∈ V.val) : (branch V i).Nonempty := ⟨i,mem_filter.mpr ⟨h,rfl⟩⟩

def representative (V : C.Vertex) (i : Fin m) : Fin m :=
  if h : i ∈ V.val then (branch V i).min' (hits h) else first V

theorem rep_mem (h : i ∈ V.val) : representative V i ∈ branch V i := by
  rw [representative,dite_eq_left h]
  exact min'_mem _ _

theorem rep_pos (h : i ∈ V.val) : C.point V.val (representative V i) = C.point V.val i :=
  (mem_filter.mp (rep_mem h)).2

theorem rep_in (h : i ∈ V.val) : representative V i ∈ V.val :=
  (mem_filter.mp (rep_mem h)).1

theorem canonical_rep (h : i ∈ V.val) : Canonical V (representative V i) := by
  refine ⟨rep_in h,?_⟩
  intro j hj eq
  rw [rep_pos h] at eq
  rw [representative,dite_eq_left h]
  exact min'_le _ _ (mem_filter.mpr ⟨hj,eq⟩)

theorem Canonical.unique (a : Canonical V i) (b : Canonical V j)
    (e : C.point V.val i = C.point V.val j) : i = j :=
  le_antisymm (a.2 j b.1 e.symm) (b.2 i a.1 e)

theorem Canonical.rep (a : Canonical V i) : representative V i = i :=
  (canonical_rep a.1).unique a (rep_pos a.1)

theorem rep_eq (a : i ∈ V.val) (b : j ∈ V.val) (e : C.point V.val i = C.point V.val j) :
    representative V i = representative V j :=
  (canonical_rep a).unique (canonical_rep b) ((rep_pos a).trans (e.trans (rep_pos b).symm))

theorem canonical_first (V : C.Vertex) : Canonical V (first V) :=
  ⟨first_mem V,fun _ h _ => first_le h⟩

theorem second_exists (V : C.Vertex) : ∃ j, Canonical V j ∧ C.Fork V.val (first V) j := by
  obtain ⟨i,j,f⟩ := C.at_vertex V.property
  by_cases h : C.point V.val (first V) = C.point V.val i
  · exact ⟨_,canonical_rep f.right,f.vertex,first_mem V,rep_in f.right,
      by rw [h,rep_pos f.right]; exact f.split⟩
  exact ⟨_,canonical_rep f.left,f.vertex,first_mem V,rep_in f.left,
    by rw [rep_pos f.left]; exact h⟩

def second (V : C.Vertex) : Fin m := (second_exists V).choose

theorem canonical_second (V : C.Vertex) : Canonical V (second V) :=
  (second_exists V).choose_spec.1

theorem anchors (V : C.Vertex) : C.Fork V.val (first V) (second V) :=
  (second_exists V).choose_spec.2

end Tree

end LeanK6.Divisibility.Moduli
end
