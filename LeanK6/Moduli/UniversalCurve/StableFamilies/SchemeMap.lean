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

public import LeanK6.Moduli.UniversalCurve.StableFamilies.CoarseSpaces

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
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


namespace Atlas
variable (P : Atlas F) (i j k : P.I)

variable {A : SchemeOver}

theorem maps_ext {u v : P.scheme ⟶ A}
    (e : ∀ i : P.I, P.into i ≫ u = P.into i ≫ v) : u = v := by
  apply over_ext
  apply Multicoequalizer.hom_ext P.gluedData.diagram
  intro i
  exact congrArg (fun f : space (P.U i) ⟶ A => f.left) (e i)

variable (a : ∀ i : P.I, space (P.U i) ⟶ A)
variable (h : ∀ i j : P.I, send (P.left i j) ≫ a i = send (P.right i j) ≫ a j)

def assemble :
    P.scheme.left ⟶ A.left :=
  Multicoequalizer.desc P.gluedData.diagram _ (fun i => (a i).left) (by
    rintro ⟨i,j⟩
    have e := h i j
    rw [← P.swap_left,send_comp] at e
    exact congrArg (fun f : space (P.V i j) ⟶ A => f.left) e)

theorem piece : (P.into i).left ≫ P.assemble a h = (a i).left :=
  Multicoequalizer.π_desc P.gluedData.diagram _ _ _ i

def assembleOver : P.scheme ⟶ A :=
  Over.homMk (P.assemble a h) (by
    apply Multicoequalizer.hom_ext P.gluedData.diagram
    intro i
    change (P.into i).left ≫ _ = (P.into i).left ≫ _
    rw [← Category.assoc,P.piece,Over.w,Over.w])

theorem assemble_piece : P.into i ≫ P.assembleOver a h = a i := over_ext (P.piece i a h)

variable (v : ∀ {X : Site}, (space X ⟶ P.scheme) → (space X ⟶ A))
variable (l : ∀ {X Y : Site} (u : space X ⟶ P.scheme) (f : Y ⟶ X),
  v (send f ≫ u) = send f ≫ v u)

def byPoints : P.scheme ⟶ A :=
  P.assembleOver (fun i => v (P.into i))
    (fun i j => by rw [← l,← l,P.glue_condition])

theorem byPoints_apply (u : space X ⟶ P.scheme) :
    u ≫ P.byPoints v l = v u := by
  apply separated (P.covers u)
  rintro Y f ⟨i,a,e⟩
  rw [← Category.assoc,e,Category.assoc,byPoints,P.assemble_piece,← l,← e,l]

end Atlas

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
