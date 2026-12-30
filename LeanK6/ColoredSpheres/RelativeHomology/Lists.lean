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

public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
An ordered partition of a word into four nonempty peripheral lists in the order of the
Hochschild chain.
-/

namespace LeanK6.PeriodMaps.FourFaces

variable {I : Type*} [DecidableEq I]

def tally (p : List I) (i : I) : ℕ := p.count i

theorem tally_append (p q : List I) (i : I) :
    tally (p ++ q) i = tally p i + tally q i := by simp [tally]

theorem tally_perm {p q : List I} :
    tally p = tally q ↔ p.Perm q := by
  rw [List.perm_iff_count]
  exact funext_iff

structure Lists (d : I → ℕ) where
  e : List I
  a : List I
  b : List I
  c : List I
  he : e ≠ []
  ha : a ≠ []
  hb : b ≠ []
  hc : c ≠ []
  content : tally (e ++ (a ++ (b ++ c))) = d

namespace Lists
variable {d : I → ℕ}

def leaves (j : Lists d) := j.e ++ (j.a ++ (j.b ++ j.c))
theorem perm {p : List I} (j : Lists (tally p)) : j.leaves.Perm p :=
  tally_perm.mp j.content

theorem lengths {p : List I} (j : Lists (tally p)) :
    j.e.length + (j.a.length + (j.b.length + j.c.length)) = p.length := by
  simpa [leaves] using j.perm.length_eq

theorem length_lower {p : List I} (j : Lists (tally p)) : 4 ≤ p.length := by
  have := j.lengths
  have := List.length_pos_iff.mpr j.he
  have := List.length_pos_iff.mpr j.ha
  have := List.length_pos_iff.mpr j.hb
  have := List.length_pos_iff.mpr j.hc
  omega

end Lists

end LeanK6.PeriodMaps.FourFaces
