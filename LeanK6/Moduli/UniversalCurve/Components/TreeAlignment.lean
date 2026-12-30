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

public import LeanK6.Moduli.UniversalCurve.StableFamilies.RationalTree

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 110000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open Finset Topology Filter


open CategoryTheory CategoryTheory.Limits Opposite Algebraic.Fibered

namespace Models

variable {X Y Z W : Site} {F : Siteᵒᵖ ⥤ Type 1}


open Universal AlgebraicGeometry

variable {A B D : SchemeOver}

open ProjectiveLine Components
variable {m : ℕ} {K : Type} [Field K] [Algebra ℂ K] {hm : 2 ≤ m}
variable {p : A ⟶ space (spec K)} {s : Option (Fin m) → (space (spec K) ⟶ A)}
variable (G : RationalTree hm p s)

structure Alignment (G : RationalTree hm p s) (d : Data m K) where
  vertex : G.tree.Vertex ≃ Components.Vtx d
  edge : G.tree.Node ≃ Components.Edge d
  lower : ∀ N : G.tree.Node, vertex N.val = (edge N).val
  upper : ∀ N, vertex (G.tree.parent N) = Components.upper d (edge N)
  platform : ∀ i, vertex (G.tree.platform hm i) = (Data.Field.reconstruct d).platform hm i
  a : G.tree.Vertex → K
  b : G.tree.Vertex → K
  ne : ∀ V, a V ≠ b V
  attachment : ∀ N, G.attachment N =
    a (G.tree.parent N) + (b (G.tree.parent N) - a (G.tree.parent N)) * Components.attaching d (edge N)
  marks : ∀ i, let V := G.tree.platform hm (some i)
               G.marks (some i) = PLine.affine (a V + (b V - a V) * axisValue d (vertex V) i)

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
