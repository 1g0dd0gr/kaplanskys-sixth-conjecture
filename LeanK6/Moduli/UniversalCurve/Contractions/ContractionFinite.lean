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

public import LeanK6.Moduli.UniversalCurve.Contractions.ContractionAlign

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 8400
set_option maxRecDepth 4700

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open CategoryTheory Opposite Algebraic.Fibered


open Models Geometry ProjectiveLine Universal
open Finset
variable {A : SchemeOver} {m : ℕ} {K : Type} [Field K] [Algebra ℂ K] {hm : 2 ≤ m}
variable {p : A ⟶ space (spec K)} {s : Option (Fin m) → (space (spec K) ⟶ A)}

namespace Models.RationalTree

variable (G : RationalTree hm p s) (hs : Function.Injective s)
  (ho : G.marks none = PLine.infinity)

include hs ho

theorem finite_marks (i : Fin m) : ∃ a, G.marks (some i) = PLine.affine a := by
  rcases PLine.cases (G.marks (some i)) with k|k
  · exact k
  have e : s (some i) = Geometry.constant PLine.infinity ≫ G.branch (G.tree.leaf hm i) :=
    (G.marked _ _ _).mpr ⟨rfl,k.symm⟩
  by_cases h : (G.tree.leaf hm i).val = univ
  · have g : s none = Geometry.constant PLine.infinity ≫ G.branch (G.tree.leaf hm i) :=
      (G.marked _ _ _).mpr ⟨Subtype.ext h,ho.symm⟩
    exact (Option.some_ne_none i (hs (e.trans g.symm))).elim
  exact (G.free _ ⟨G.tree.leaf hm i,h⟩ e).elim

theorem root_alignment : ∃ d : Data m K, Nonempty (Alignment G d) :=
  G.exists_alignment hs (G.finite_marks hs ho)

end Models.RationalTree

end LeanK6.Divisibility.RootAlgebra.Ratios
end
