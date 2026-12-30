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

public import LeanK6.Moduli.UniversalCurve.StableFamilies.AlignedLine
public import LeanK6.Moduli.UniversalCurve.Components.TreeGlue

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
variable {G : RationalTree hm p s} {d : Data m K}

namespace Alignment

variable (a : Alignment G d)
open Geometry

def fromLine (V : G.tree.Vertex) : line (spec K) ⟶ Geometry.curve hm d :=
  (a.axis V).inv ≫ branch hm d (a.vertex V)

def toLine (W : Vtx d) : line (spec K) ⟶ A :=
  (a.axis (a.vertex.symm W)).hom ≫ G.branch (a.vertex.symm W)

theorem toLine_at (V : G.tree.Vertex) :
    a.toLine (a.vertex V) = (a.axis V).hom ≫ G.branch V := by
  rw [toLine,Equiv.symm_apply_apply]

theorem fromLine_compatible : G.Compatible a.fromLine := by
  intro N
  have t : Geometry.constant PLine.infinity ≫ (a.axis N.val).inv =
      Geometry.constant PLine.infinity := by
    rw [← cancel_mono (a.axis N.val).hom,Category.assoc,Iso.inv_hom_id,Category.comp_id,a.axis_root]
  have r : Geometry.constant (PLine.affine (G.attachment N)) ≫ (a.axis (G.tree.parent N)).inv =
      Geometry.constant (PLine.affine (attaching d (a.edge N))) := by
    rw [← a.axis_attach,Category.assoc,Iso.hom_inv_id,Category.comp_id]
  rw [fromLine,fromLine,← Category.assoc,← Category.assoc,t,r,a.lower,a.upper]
  exact node_agreement hm d _

theorem toLine_compatible [IsAlgClosed K] : (canonicalTree hm d).Compatible a.toLine := by
  change ∀ M : Edge d, Geometry.constant PLine.infinity ≫ a.toLine M.val =
      Geometry.constant (PLine.affine (attaching d M)) ≫ a.toLine (Components.upper d M)
  intro M
  obtain ⟨N,rfl⟩ := a.edge.surjective M
  rw [← a.lower,← a.upper,toLine_at,toLine_at,← Category.assoc,← Category.assoc,a.axis_root,
    a.axis_attach]
  exact G.compatible_branch N

end Alignment

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
