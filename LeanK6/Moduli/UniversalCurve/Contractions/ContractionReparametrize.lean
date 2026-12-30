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

public import LeanK6.Moduli.UniversalCurve.Contractions.ContractionBasis
public import LeanK6.Moduli.UniversalCurve.StableFamilies.Projectivities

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

abbrev iso (V : G.tree.Vertex) := automorphism (spec K) (F.change V)

def branch (V : G.tree.Vertex) : line (spec K) ⟶ A := (F.iso V).inv ≫ G.branch V

theorem point (V : G.tree.Vertex) (z : PLine K) :
    Geometry.constant (FractionalLinear.act (F.change V) z) ≫ F.branch V =
      Geometry.constant z ≫ G.branch V := by
  rw [← at_constant,branch,Category.assoc]
  exact congrArg (Geometry.constant z ≫ ·) ((F.iso V).hom_inv_id_assoc (G.branch V))

theorem node (N : G.tree.Node) :
    Geometry.constant PLine.infinity ≫ F.branch N.val =
      Geometry.constant PLine.infinity ≫ G.branch N.val :=
  by simpa only [F.fixed] using F.point N.val PLine.infinity

theorem over (V : G.tree.Vertex) : F.branch V ≫ p = proj (spec K) := by
  rw [branch,Category.assoc,G.over]
  exact projectivity_base _ _

theorem closed (V : G.tree.Vertex) : AlgebraicGeometry.IsClosedImmersion (F.branch V).left := by
  have := G.closed V
  change AlgebraicGeometry.IsClosedImmersion
    (((Over.forget _).mapIso (F.iso V)).inv ≫ (G.branch V).left)
  infer_instance

theorem image (V : G.tree.Vertex) :
    Set.range (F.branch V).left = Set.range (G.branch V).left := by
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨(F.iso V).inv.left x,rfl⟩
  rintro ⟨x,rfl⟩
  exact ⟨(F.iso V).hom.left x,
    congrArg (fun f : line (spec K) ⟶ A => f.left x)
      ((F.iso V).hom_inv_id_assoc (G.branch V))⟩

def attachment (N : G.tree.Node) : K := (F.finite_attachment N).choose

theorem at_attachment (N : G.tree.Node) :
    FractionalLinear.act (F.change (G.tree.parent N)) (PLine.affine (G.attachment N)) =
      PLine.affine (F.attachment N) :=
  (F.finite_attachment N).choose_spec

end NormalizedFrames

end Models.RationalTree

end LeanK6.Divisibility.RootAlgebra.Ratios
end
