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

public import LeanK6.Moduli.UniversalCurve.Components.TreePieces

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

namespace RationalTree

open Geometry

variable (f : G.tree.Vertex → (line (spec K) ⟶ B))

def Compatible : Prop :=
  ∀ N : G.tree.Node, constant PLine.infinity ≫ f N.val =
    constant (PLine.affine (G.attachment N)) ≫ f (G.tree.parent N)

theorem compatible_branch : G.Compatible G.branch := by
  intro N
  exact over_ext (G.meet N).w

variable (h : G.Compatible f)
include h

theorem adjacent {X : Scheme.{0}} (N : G.tree.Node)
    (a b : X ⟶ (line (spec K)).left)
    (k : a ≫ G.piece N.val = b ≫ G.piece (G.tree.parent N)) :
    a ≫ (f N.val).left = b ≫ (f (G.tree.parent N)).left := by
  obtain ⟨t,l,r⟩ := (G.meet N).exists_lift a b k
  rw [← l,← r,Category.assoc,Category.assoc]
  exact congrArg (fun j : space (spec K) ⟶ B => t ≫ j.left) (h N)

theorem agree : ClosedCover.Agree G.piece (fun V => (f V).left) := by
  intro V W X a b k
  by_cases e : V = W
  · subst W
    have : IsClosedImmersion (G.piece V) := G.closed V
    rw [(cancel_mono (G.piece V)).mp k]
  rcases isEmpty_or_nonempty X with emp | nex
  · exact isInitialOfIsEmpty.hom_ext _ _
  let x : X := Classical.choice nex
  have r : G.piece V (a x) = G.piece W (b x) := congrArg
    (fun j : X ⟶ A.left => j x) k
  rcases G.neighbors (V:=V) (W:=W) ⟨a x,rfl⟩ ⟨b x,r.symm⟩ e with
    ⟨N,rfl,rfl⟩|⟨N,rfl,rfl⟩
  · exact G.adjacent f h N a b k
  · exact (G.adjacent f h N b a k.symm).symm

theorem descend : ∃! r : A ⟶ B, ∀ V, G.branch V ≫ r = f V := by
  have := G.reduced
  obtain ⟨g,t,_⟩ := G.pieces.descend (G.agree f h)
  have u : g ≫ B.hom = A.hom := by
    apply G.pieces.ext
    intro V
    rw [← Category.assoc,t V,Over.w]
    exact (Over.w (G.branch V)).symm
  let r : A ⟶ B := Over.homMk g u
  have k (V : G.tree.Vertex) : G.branch V ≫ r = f V := over_ext (t V)
  exact ⟨r,k,fun l a => G.ext fun V => (a V).trans (k V).symm⟩

def glue := (G.descend f h).exists.choose

theorem glue_at (V : G.tree.Vertex) : G.branch V ≫ G.glue f h = f V :=
  (G.descend f h).exists.choose_spec V

end RationalTree

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
