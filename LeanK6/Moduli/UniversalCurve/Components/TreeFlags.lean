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

public import LeanK6.Moduli.UniversalCurve.Components.TreeComparison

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
variable {G : RationalTree hm p s}

variable {q : B ⟶ space (spec K)} {r : Option (Fin m) → (space (spec K) ⟶ B)}
variable {H : RationalTree hm q r} {e : A ≅ B}

namespace TreeIsomorphism

open Geometry
variable (U : TreeIsomorphism G H e)

theorem marks_at (i : Option (Fin m)) :
    Geometry.constant (G.marks i) ≫ (U.a (G.tree.platform hm i)).hom =
      Geometry.constant (H.marks i) := by
  apply H.cancel (U.v (G.tree.platform hm i))
  rw [Category.assoc,U.commutes,← Category.assoc,
    ← (G.marked i _ _).mpr ⟨rfl,rfl⟩,U.marked]
  exact (H.marked i _ _).mpr ⟨U.marks i,rfl⟩

variable (N : G.tree.Node) (M : H.tree.Node)
variable (l : U.v N.val = M.val) (k : U.v (G.tree.parent N) = H.tree.parent M)
include l k

theorem at_branches :
    (Geometry.constant PLine.infinity ≫ (U.a N.val).hom) ≫ H.branch M.val =
      (Geometry.constant (PLine.affine (G.attachment N)) ≫
        (U.a (G.tree.parent N)).hom) ≫ H.branch (H.tree.parent M) := by
  rw [← l,← k,Category.assoc,Category.assoc,U.commutes,U.commutes,← Category.assoc,
    G.compatible_branch,Category.assoc]

theorem at_node :
    Geometry.constant PLine.infinity ≫ (U.a N.val).hom = Geometry.constant PLine.infinity ∧
    Geometry.constant (PLine.affine (G.attachment N)) ≫ (U.a (G.tree.parent N)).hom =
      Geometry.constant (PLine.affine (H.attachment M)) := by
  let a := Geometry.constant PLine.infinity ≫ (U.a N.val).hom
  let b := Geometry.constant (PLine.affine (G.attachment N)) ≫ (U.a (G.tree.parent N)).hom
  obtain ⟨t,u,v⟩ := (H.meet M).exists_lift a.left b.left
    (congrArg (fun f : space (spec K) ⟶ B => f.left) (U.at_branches N M l k))
  have q : a ≫ proj (spec K) = 𝟙 _ := by
    rw [show a = Geometry.constant PLine.infinity ≫ (U.a N.val).hom from rfl,Category.assoc,U.over,constant_base]
  have g : t = 𝟙 _ := by
    have w := congrArg (· ≫ (proj (spec K)).left) u
    rw [Category.assoc,constant_over,Category.comp_id] at w
    exact w.trans (congrArg (fun f : space (spec K) ⟶ space (spec K) => f.left) q)
  rw [g,Category.id_comp] at u v
  exact ⟨over_ext u.symm,over_ext v.symm⟩

theorem node_left : Geometry.constant PLine.infinity ≫ (U.a N.val).hom =
    Geometry.constant PLine.infinity := (U.at_node N M l k).1

theorem node_right : Geometry.constant (PLine.affine (G.attachment N)) ≫
    (U.a (G.tree.parent N)).hom = Geometry.constant (PLine.affine (H.attachment M)) :=
  (U.at_node N M l k).2

end TreeIsomorphism

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
