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

public import LeanK6.Moduli.UniversalCurve.Contractions.ContractionTransformed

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

variable {G : RationalTree hm p s}
open Contraction

namespace NormalizedFrames

variable (F : G.NormalizedFrames)

def tree : RationalTree hm p s where
  reduced := G.reduced
  connected := G.connected
  tree := G.tree
  branch := F.branch
  over := F.over
  closed := F.closed
  cover x := by
    obtain ⟨V,h⟩ := G.cover x
    exact ⟨V,by rw [F.image]; exact h⟩
  separate V W h g := by rw [F.image,F.image]; exact G.separate V W h g
  attachment := F.attachment
  meet := F.meet
  nodes := by
    intro M N e
    exact G.nodes ((F.node M).symm.trans (e.trans (F.node N)))
  marks := F.marks
  marked := F.marked
  free i N := by rw [F.node]; exact G.free i N
  stable V := by
    obtain ⟨a,b,c⟩ := F.triple V
    exact ⟨F.special V a,F.special V b,F.special V c⟩

theorem output : F.tree.marks none = PLine.infinity := F.root

end NormalizedFrames

variable (G)

def normalized : RationalTree hm p s := (Classical.choice G.basis_exists).tree

theorem normalized_output : G.normalized.marks none = PLine.infinity :=
  (Classical.choice G.basis_exists).output

theorem normalized_alignment (hs : Function.Injective s) :
    ∃ d : Data m K, Nonempty (Alignment G.normalized d) :=
  G.normalized.root_alignment hs G.normalized_output

end Models.RationalTree

end LeanK6.Divisibility.RootAlgebra.Ratios
end
