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

public import LeanK6.Moduli.UniversalCurve.Contractions.ContractionFlags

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
  (hi : ∀ i, ∃ a, G.marks (some i) = PLine.affine a)

include hs in
theorem label_ne {V : G.tree.Vertex} {i j : Fin m} (f : G.tree.Fork V.val i j) :
    G.label hi V i ≠ G.label hi V j := by
  intro e
  have k : Geometry.constant (PLine.affine (G.label hi V i)) ≫ G.branch V =
      Geometry.constant (PLine.affine (G.label hi V j)) ≫ G.branch V := by rw [e]
  rcases G.label_cases hi V f.left with a|⟨M,hM,a⟩ <;>
    rcases G.label_cases hi V f.right with b|⟨N,hN,b⟩ <;> rw [a,b] at k
  · exact f.ne (Option.some.inj (hs k))
  · exact G.free _ N k
  · exact G.free _ M k.symm
  · have same : M = N := G.nodes k
    subst N
    have l := G.tree.parent_above M
    rw [hM.1] at l
    exact f.split (G.tree.constant M.val.property V.property l hM.2 hN.2)

theorem label_eq {V W : G.tree.Vertex} (h : W.val ⊂ V.val) {i j : Fin m}
    (g : i ∈ W.val) (k : j ∈ W.val) : G.label hi V i = G.label hi V j := by
  obtain ⟨N,rfl,u⟩ := bridge h
  rw [G.at_child hi _ (u g),G.at_child hi _ (u k)]

end Models.RationalTree

end LeanK6.Divisibility.RootAlgebra.Ratios
end
