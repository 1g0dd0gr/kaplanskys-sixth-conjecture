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

public import LeanK6.Moduli.RootStacks.BoundaryDivisors.Equation

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 4800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.RootAlgebra
open Algebraic MvPolynomial
open scoped Classical

open Moduli Moduli.Tree

namespace Slice
variable {m : ℕ}

theorem seam_separate (T : Tree m) (r : ℕ) (D E : Cut m) (h : D ≠ E) :
    Ideal.Quotient.mk (seamIdeal T r D) ((universal T r).sectionVal (.inr E)) ∈
      nonZeroDivisors (Ring T r ⧸ seamIdeal T r D) := by
  by_cases hD : D.val ∈ T.vertices
  · by_cases hE : E.val ∈ T.vertices
    · have d : seamIdeal T r D = divisorIdeal (D.strand hD) r := seam_node (D.strand hD) r
      have e : (universal T r).sectionVal (.inr E) = parameter (E.strand hE) r :=
        section_node _ (E.strand hE)
      rw [d,divisor_eq,e]
      apply Principal.regular_mod_face (sliceDenom T r) _ (i := .inr (E.strand hE))
      intro he
      exact h (congrArg Tree.cut (Sum.inr.inj (Set.mem_singleton_iff.mp he)).symm)
    · rw [section_outside _ _ hE,map_one]
      exact one_mem _
  · have : Subsingleton (Ring T r ⧸ seamIdeal T r D) :=
      Ideal.Quotient.subsingleton_iff.mpr (seam_off _ _ hD)
    exact mem_nonZeroDivisors_iff.mpr
      ⟨fun _ _ => Subsingleton.elim _ _,fun _ _ => Subsingleton.elim _ _⟩

end Slice

end LeanK6.Divisibility.RootAlgebra
end
