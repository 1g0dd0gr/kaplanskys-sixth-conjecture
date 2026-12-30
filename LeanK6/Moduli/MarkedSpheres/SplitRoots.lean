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

public import LeanK6.Moduli.MarkedSpheres.Boundary

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open LeanK6.PeriodMaps.Spheres
open Topology Filter Finset
open scoped Classical

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}
namespace Matches

variable {t s n a : ℕ} {J : Join t s n a} {C : Tree t} {D : Tree s} {G : Tree n}
  {h : Grafted J C D G} {ht : 2 ≤ t} {hs : 2 ≤ s}
  {A : C.Flags r} {B : D.Flags r} {E : G.Flags r}

open Grafted

def left (h : Grafted J C D G) (E : G.Flags r) (z : Phase r) : C.Flags r :=
  (fun i => i.elim (E.1 none) fun j =>
    if j = ⟨a,J.mark⟩ then z else E.1 (some (outMap J j)), fun U => E.2 (h.outNode U))

def right (h : Grafted J C D G) (ht : 2 ≤ t) (hs : 2 ≤ s) (E : G.Flags r) (z : Phase r) :
    D.Flags r :=
  (fun i => i.elim (E.2 (h.inNode ht (D.top hs)) / z) (fun j => E.1 (some (inMap J j))),
    fun V => E.2 (h.inNode ht V.val))

theorem left_seam (h : Grafted J C D G) (E : G.Flags r) (z : Phase r) :
    (left h E z).1 (some ⟨a,J.mark⟩) = z := by simp [left]

theorem split (h : Grafted J C D G) (ht : 2 ≤ t) (hs : 2 ≤ s) (E : G.Flags r) (z : Phase r) :
    Matches h ht hs (left h E z) (right h ht hs E z) E := by
  refine ⟨rfl,?_,?_,?_,fun _ => rfl,fun _ => rfl⟩
  · rw [left_seam]
    exact (mul_div_cancel _ _).symm
  · intro i hi
    simp [left,out_eq J,hi,outMap_eq J hi]
  intro i hi
  simp [right,inMap_eq J hi]

theorem recover_left (u : Matches h ht hs A B E) :
    left h E (A.1 (some ⟨a,J.mark⟩)) = A := by
  refine Prod.ext (funext ?_) (funext u.oldNode)
  rintro (_|i)
  · exact u.outer
  by_cases e : i = ⟨a,J.mark⟩
  · subst i
    exact left_seam _ _ _
  have o : outMap J i ∉ run n a s := by rw [← out_eq J, out_choice]; exact e
  simpa [left,e] using u.oldMark (outMap J i) o

theorem recover_right (u : Matches h ht hs A B E) :
    right h ht hs E (A.1 (some ⟨a,J.mark⟩)) = B := by
  refine Prod.ext (funext ?_) (funext u.newNode)
  rintro (_|i)
  · simp [right,u.seam]
  simpa [right] using u.newMark (inMap J i) (inMap_mem J i)

end Matches

namespace Matches

variable {t s n a : ℕ} {J : Join t s n a} {C : Tree t} {D : Tree s} {G : Tree n}
  {h : Grafted J C D G} {ht : 2 ≤ t} {hs : 2 ≤ s}
  {A : C.Flags r} {B : D.Flags r} {E : G.Flags r}

open Grafted

theorem single {E' : G.Flags r} (u : Matches h ht hs A B E) (v : Matches h ht hs A B E') :
    E = E' := by
  apply Prod.ext <;> funext i
  · cases i with
    | none => exact u.outer.trans v.outer.symm
    | some k =>
      by_cases e : k ∈ run n a s
      · exact (u.newMark _ e).trans (v.newMark _ e).symm
      exact (u.oldMark _ e).trans (v.oldMark _ e).symm
  rcases h.all_vertices i.val with ⟨U,q⟩|⟨V,q⟩
  · have s : U.val ≠ univ := by
      intro a
      apply i.property
      rw [q]
      change outerSet J U.val = _
      ext k
      simp [a]
    have e : i = h.outNode ⟨U,s⟩ := Subtype.ext q
    rw [e,u.oldNode,v.oldNode]
  have e : i = h.inNode ht V := Subtype.ext q
  rw [e]
  by_cases w : V.val = univ
  · have a : V = D.top hs := Subtype.ext w
    rw [a,u.seam,v.seam]
  exact (u.newNode ⟨V,w⟩).trans (v.newNode ⟨V,w⟩).symm

end Matches

end LeanK6.Divisibility.Moduli
end
