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

public import LeanK6.Moduli.UniversalCurve.Components.ComponentBijection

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

variable {q : B ⟶ space (spec K)} {r : Option (Fin m) → (space (spec K) ⟶ B)}
variable (H : RationalTree hm q r) (e : A ≅ B)

namespace RationalTree

open Geometry
variable [IsAlgClosed K]

theorem destination_at (V : G.tree.Vertex) (x : (line (spec K)).left) :
    e.hom.left (G.piece V x) ∈ Set.range (H.piece (G.destination H e V)) :=
  ⟨(G.componentMap H e V).left x,
    congrArg (fun a : line (spec K) ⟶ B => a.left x) (G.component_square H e V)⟩

theorem edge_at (N : G.tree.Node) :
    touching H.tree (G.destination H e N.val) (G.destination H e (G.tree.parent N)) := by
  have n : G.destination H e N.val ≠ G.destination H e (G.tree.parent N) := by
    intro k
    have l := (G.vertices H e).injective (show G.vertices H e N.val =
      G.vertices H e (G.tree.parent N) from k)
    exact (ne_of_ssubset (G.tree.parent_above N)) (congrArg Subtype.val l)
  have w : G.piece N.val (pt PLine.infinity) =
      G.piece (G.tree.parent N) (pt (PLine.affine (G.attachment N))) :=
    congrArg (fun a : space (spec K) ⟶ A => a.left (IsLocalRing.closedPoint K))
      (G.compatible_branch N)
  apply H.neighbors (G.destination_at H e N.val (pt PLine.infinity)) _ n
  rw [w]
  exact G.destination_at H e _ _

theorem retains_edge (V W : G.tree.Vertex) (h : touching G.tree V W) :
    touching H.tree (G.destination H e V) (G.destination H e W) := by
  rcases h with ⟨N,rfl,rfl⟩|⟨N,rfl,rfl⟩
  · exact G.edge_at H e N
  · exact Or.symm (G.edge_at H e N)

theorem touching_iff (V W : G.tree.Vertex) :
    touching G.tree V W ↔ touching H.tree (G.destination H e V) (G.destination H e W) := by
  refine ⟨G.retains_edge H e V W,fun h => ?_⟩
  have k := H.retains_edge G e.symm _ _ h
  rw [roundtrip,roundtrip] at k
  exact k

theorem component_over (hb : e.hom ≫ q = p) (V : G.tree.Vertex) :
    G.componentMap H e V ≫ proj (spec K) = proj (spec K) := by
  rw [← H.over (G.destination H e V),← Category.assoc,component_square,Category.assoc,hb,G.over,H.over]

end RationalTree

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
