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

public import LeanK6.Moduli.UniversalCurve.Components.ComponentIncidence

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

theorem constant_point (u : space (spec K) ⟶ line (spec K)) (h : u ≫ proj (spec K) = 𝟙 _) :
    ∃ z : PLine K, u = Geometry.constant z := by
  let w : Rational.Point (proj (spec K)) :=
    ⟨u,h.trans ((algSpec (CommRingCat.of ℂ)).map_id _).symm⟩
  let d := standard K
  obtain ⟨b,t⟩ := (indexed le_rfl d).surjective w
  refine ⟨ProjectiveLine.coordinate d b,?_⟩
  change w.val = _
  rw [← t,indexed_apply]
  exact congrArg (FamilyOf.raw (X:=spec K) le_rfl d (𝟙 (spec K)))
    ((ProjectiveLine.coordinate d).symm_apply_apply b).symm

variable (hb : e.hom ≫ q = p) (hs : ∀ i, s i ≫ e.hom = r i)
include hb hs

theorem platform_map (i : Option (Fin m)) :
    G.destination H e (G.tree.platform hm i) = H.tree.platform hm i := by
  let V := G.tree.platform hm i
  obtain ⟨z,h⟩ := constant_point (Geometry.constant (G.marks i) ≫ G.componentMap H e V)
    (by rw [Category.assoc,component_over G H e hb,constant_base])
  apply ((H.marked i (G.destination H e V) z).mp _).1
  rw [← hs,← h,Category.assoc,component_square,← Category.assoc]
  exact congrArg (· ≫ e.hom) ((G.marked i V (G.marks i)).mpr ⟨rfl,rfl⟩)

def compare : TreeIsomorphism G H e where
  v := G.vertices H e
  edges := G.touching_iff H e
  marks := G.platform_map H e hb hs
  a := G.componentIso H e
  commutes := G.component_square H e
  over := G.component_over H e hb
  marked := hs

end RationalTree

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
