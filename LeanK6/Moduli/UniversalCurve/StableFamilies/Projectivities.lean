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

public import LeanK6.Moduli.UniversalCurve.Representability.Fractional
public import LeanK6.Moduli.UniversalCurve.StableFamilies.Screens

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

namespace ProjectiveLine

open Data.Moving

variable {R S : Type} [CommRing R] [CommRing S]

variable (X : Site) (M : Contraction.Change X.unop)

def rebase : Relative (S:=X) (standard X.unop) (standard X.unop) where
  eval f p := (coordinate _).symm (FractionalLinear.act (M.push f.unop.hom.toRingHom)
    (coordinate _ p))
  natural f g p := by
    rw [FamilyOf.coord_pull,FractionalLinear.act_map,← coordinate_map]
    rfl

def projectivity : line X ⟶ line X :=
  FamilyOf.morphism le_rfl le_rfl (standard X.unop) (standard X.unop) (rebase X M)

theorem projectivity_base : projectivity X M ≫ proj X = proj X :=
  FamilyOf.over le_rfl le_rfl (standard X.unop) (standard X.unop) (rebase X M)

theorem projectivity_at (f : Y ⟶ X) (z : PLine Y.unop) :
    (ofPair f z).val ≫ projectivity X M =
      (ofPair f (FractionalLinear.act (M.push f.unop.hom.toRingHom) z)).val := by
  apply FamilyOf.to_line (X:=X) le_rfl (standard X.unop) (rebase X M)
    f ((coordinate _).symm z) _
  simp only [rebase,Equiv.apply_symm_apply]

def automorphism : line X ≅ line X where
  hom := projectivity X M
  inv := projectivity X (FractionalLinear.adj M)
  hom_inv_id := by
    apply Geometry.line_ext
    intro Y f z
    rw [← Category.assoc,projectivity_at,projectivity_at,FractionalLinear.adj_push,FractionalLinear.left,Category.comp_id]
  inv_hom_id := by
    apply Geometry.line_ext
    intro Y f z
    rw [← Category.assoc,projectivity_at,projectivity_at,FractionalLinear.adj_push,FractionalLinear.right,Category.comp_id]

variable {K : Type} [Field K] [Algebra ℂ K]

theorem at_constant (N : Contraction.Change K) (z : PLine K) :
    Geometry.constant z ≫ (automorphism (spec K) N).hom = Geometry.constant (FractionalLinear.act N z) :=
  projectivity_at (spec K) N (𝟙 (spec K)) z

end ProjectiveLine

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
