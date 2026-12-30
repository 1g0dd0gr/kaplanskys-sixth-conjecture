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

public import LeanK6.Moduli.UniversalCurve.Components.ComponentSupport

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

def destination (V : G.tree.Vertex) : H.tree.Vertex :=
  (H.onto_branch (G.branch V ≫ e.hom)).choose

def componentMap (V : G.tree.Vertex) : line (spec K) ⟶ line (spec K) :=
  (H.onto_branch (G.branch V ≫ e.hom)).choose_spec.choose

theorem component_square (V : G.tree.Vertex) :
    G.componentMap H e V ≫ H.branch (G.destination H e V) = G.branch V ≫ e.hom :=
  (H.onto_branch (G.branch V ≫ e.hom)).choose_spec.choose_spec

theorem roundtrip (V : G.tree.Vertex) :
    H.destination G e.symm (G.destination H e V) = V := by
  let W := G.destination H e V
  have k : (G.componentMap H e V ≫ H.componentMap G e.symm W) ≫
      G.branch (H.destination G e.symm W) = G.branch V := by
    rw [Category.assoc,component_square,← Category.assoc]
    unfold W
    rw [component_square,Category.assoc,Iso.symm_hom,Iso.hom_inv_id,Category.comp_id]
  symm
  apply G.distinct
  rintro _ ⟨x,rfl⟩
  refine ⟨(G.componentMap H e V ≫ H.componentMap G e.symm W).left x,?_⟩
  exact congrArg (fun t : line (spec K) ⟶ A => t.left x) k

def vertices : G.tree.Vertex ≃ H.tree.Vertex :=
  ⟨G.destination H e,H.destination G e.symm,G.roundtrip H e,H.roundtrip G e.symm⟩

theorem component_reverse (V : G.tree.Vertex) :
    H.componentMap G e.symm (G.destination H e V) ≫ G.branch V =
      H.branch (G.destination H e V) ≫ e.inv := by
  have k := H.component_square G e.symm (G.destination H e V)
  rw [roundtrip] at k
  exact k

def componentIso (V : G.tree.Vertex) : line (spec K) ≅ line (spec K) where
  hom := G.componentMap H e V
  inv := H.componentMap G e.symm (G.destination H e V)
  hom_inv_id := by
    apply G.cancel V
    rw [Category.assoc,component_reverse,← Category.assoc,component_square,Category.assoc,
      Iso.hom_inv_id,Category.comp_id,Category.id_comp]
  inv_hom_id := by
    apply H.cancel (G.destination H e V)
    rw [Category.assoc,component_square,← Category.assoc,component_reverse,Category.assoc,
      Iso.inv_hom_id,Category.comp_id,Category.id_comp]

end RationalTree

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
