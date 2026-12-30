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

public import LeanK6.Moduli.UniversalCurve.StableFamilies.TransportLines
public import LeanK6.Moduli.UniversalCurve.StableFamilies.SmoothMarkings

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

open Geometry ProjectiveLine

variable {m : ℕ} {K : Type} [Field K] [Algebra ℂ K]

def touching (T : Tree m) (V W : T.Vertex) : Prop :=
  (∃ N : T.Node, V = N.val ∧ W = T.parent N) ∨
  (∃ N : T.Node, W = N.val ∧ V = T.parent N)

def flagged {T : Tree m} (branch : T.Vertex → (line (spec K) ⟶ A))
    (s : Option (Fin m) → (space (spec K) ⟶ A)) (V : T.Vertex) (z : PLine K) : Prop :=
  (∃ i, s i = constant z ≫ branch V) ∨
    ∃ N : T.Node, constant PLine.infinity ≫ branch N.val = constant z ≫ branch V

structure RationalTree (hm : 2 ≤ m) (q : A ⟶ space (spec K))
    (s : Option (Fin m) → (space (spec K) ⟶ A)) where
  reduced : AlgebraicGeometry.IsReduced A.left
  connected : ConnectedSpace A.left
  tree : Tree m
  branch : tree.Vertex → (line (spec K) ⟶ A)
  over : ∀ V, branch V ≫ q = proj (spec K)
  closed : ∀ V, IsClosedImmersion (branch V).left
  cover : ∀ x : A.left, ∃ V, x ∈ Set.range (branch V).left
  separate : ∀ V W, V ≠ W → ¬ touching tree V W →
    Disjoint (Set.range (branch V).left) (Set.range (branch W).left)
  attachment : tree.Node → K
  meet : ∀ N : tree.Node, IsPullback (constant PLine.infinity).left
    (constant (PLine.affine (attachment N))).left (branch N.val).left (branch (tree.parent N)).left
  nodes : Function.Injective (fun N : tree.Node => constant PLine.infinity ≫ branch N.val)
  marks : Option (Fin m) → PLine K
  marked : ∀ i V z, s i = constant z ≫ branch V ↔ V = tree.platform hm i ∧ z = marks i
  free : ∀ i (N : tree.Node), s i ≠ constant PLine.infinity ≫ branch N.val
  stable : ∀ V, flagged (T:=tree) branch s V (PLine.affine 0) ∧
    flagged (T:=tree) branch s V (PLine.affine 1) ∧ flagged (T:=tree) branch s V PLine.infinity

namespace Geometry
open Components

variable [IsAlgClosed K] (hm : 2 ≤ m) (d : Data m K)

theorem tree_connected : ConnectedSpace (Geometry.curve hm d).left := by
  have := connected hm d
  have : Nonempty (Geometry.curve hm d).left :=
    ⟨(FamilyOf.mark (X:=spec K) hm d none).left (IsLocalRing.closedPoint K)⟩
  exact ⟨this⟩

def canonicalTree : RationalTree hm (π hm d) (FamilyOf.mark (X:=spec K) hm d) where
  reduced := reduced hm d
  connected := tree_connected hm d
  tree := Data.Field.reconstruct d
  branch := branch hm d
  over := branch_base hm d
  closed := closed hm d
  cover := joint hm d
  separate V W := separate hm d V W
  attachment := attaching d
  meet := intersection_scheme hm d
  nodes := injective_nodes hm d
  marks := labelPosition d (RingHom.id K) hm
  marked i V z := mark_position hm d V i z
  free := mark_smooth hm d
  stable V := three_special hm d V

end Geometry

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
